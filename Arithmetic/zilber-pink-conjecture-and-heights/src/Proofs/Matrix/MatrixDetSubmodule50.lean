import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Matrix.MatrixDetSubmoduleEq50
import Proofs.MvPolynomial.MvpolyMatrixSubgroup16
import Proofs.Matrix.MatrixSubmoduleLinearMap72
import Proofs.Matrix.MatrixSubgroupComplex8
import Proofs.Matrix.MatrixSubgroupCoprime
import Proofs.IntermediateField.IntermediateFieldFinrankRingHomMem

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2152
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 aux_sym_3395 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 aux_sym_6058 auxDef_8790)
open aux_sym_2902 (aux_sym_6933 aux_sym_9260)
open aux_sym_4504.K (aux_iff_lem_2089 aux_eq_lem_8832 aux_eq_lem_14076 aux_lem_33225 aux_lem_5129 aux_lem_3587 aux_iff_lem_611 aux_sym_10111)
variable {D : AuxStruct54} {d M N p j r : ℕ} {α β : aux_sym_5046 D.n ℚ} {γ : aux_sym_5527 D.n} {v : aux_sym_360 p}
  {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {C : D.AuxNs171} {g η : T.G} {A : Subgroup T.G}
theorem aux_lem_8132 {ℱ : ℕ → ℕ} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_1168 : aux_sym_4729.M.aux_sym_10087 ℱ) {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {R} (z₀ : aux_sym_4729.M.aux_sym_3305 D c 𝔱 R) :
    aux_sym_4729.M.aux_sym_10112 (ℱ (ℱ R)) fun _ v => ∀ δ, aux_sym_6522 v c 𝔱 δ → complexDef_555 v.V δ ∧ complexDef_555 v.V δ⁻¹ := by
  obtain ⟨e, aux_sym_10448, he⟩ := aux_sym_1168 D c 𝔱 R z₀
  have al := fun i j => aux_sym_4729.M.aux_lem_1861 (aux_sym_10448 i j)
  have b := z₀.2.1
  have := aux_sym_10862.aux_sym_78 z₀.1.1
  let E : aux_sym_5046 D.n aux_sym_4014 := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap aux_sym_4014 ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap aux_sym_4014 ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap aux_sym_4014 ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • aux_sym_135 c ∈ aux_sym_13 𝔱 := Submodule.smul_mem _ _
    (L.aux_lem_3956.2 fun φ => L.aux_lem_33201.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (aux_sym_4729.M.of_complex_lem_823 fun q : _ × _ => aux_sym_4729.M.aux_mem_lem_463 (aux_sym_10448 q.1 q.2))
    (aux_sym_4729.M.of_complex_lem_823 fun q : _ × _ => aux_sym_4729.M.aux_mem_lem_463 (c := (E⁻¹ q.1 q.2).1) (aux_sym_10862.aux_lem_18589 (E := of e) aux_sym_10448 F
      ((Fintype.card_fin _).trans_le (z₀.1.2.1.1.trans (aux_sym_10862.aux_sym_3 R))) (by omega) q.1 q.2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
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
theorem aux_lem_21976 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_8806 : auxDef_13030) (aux_sym_1168 : aux_sym_4729.M.aux_sym_10087 ℱ) : aux_sym_4729.M.coprimeDef_10 (aux_sym_4729.aux_sym_8270 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, aux_sym_7414, is, _, _⟩ := z₀.aux_sym_6542
  have := aux_sym_10862.aux_sym_78 z₀.sd.1
  refine ⟨fun r N U => ?_, aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 R D.n M0) fun p V hp _ al lt N j c => ⟨aux_decl_11 o (subgroupDef_39 ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    of_prime_coprime_lem is M0 hp c, ?_, fun d η A' cd h l g a => mem_of_coprime_lem_3 hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (aux_lem_8132 aux_sym_10862 aux_sym_1168 b) (aux_sym_4729.M.coprime_lem_5 M0)) fun p V hp _ ⟨aux_sym_5736, aux_sym_3979⟩ lt N j A δ cN l ty g hg fx => ?_⟩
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
theorem aux_lem_7259 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (ta : aux_sym_7922.auxDef_3080) (h2 : aux_sym_7922.auxDef_11297) (aux_sym_7513 : idealRingHomDef_3) (aux_sym_2103 : aux_sym_4729.M.complexDef_243 ℱ S) (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S) : aux_sym_4729.M.coprimeDef_26 (aux_sym_4729.aux_sym_8270 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, aux_sym_7414, is, _, _⟩ := z₀.aux_sym_6542
  have := aux_sym_10862.aux_sym_78 z₀.sd.1
  refine aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (aux_sym_2103 D C M T o m R z₀).2 (aux_sym_6360 D C M T o m R z₀).2.1) fun p V _ _ ⟨aux_sym_1028, aux_sym_6360⟩ lt aux_sym_6690 d cd al η h η' hη => ?_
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
namespace aux_sym_6671.aux_sym_3000.aux_sym_3159
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5701 aux_sym_3254 AuxNs235 auxDef_9)
variable {D : AuxStruct54} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : aux_sym_360 p} {y : aux_sym_3583 D.n ℝ}
  {f f' : T.R}
theorem mem_of_prime_lem_70 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_5387 : aux_sym_4729.M.coprimeDef_26 ℱ S) (al : aux_sym_4729.M.auxDef_8567 ℱ S) {M R r} (z₀ : aux_sym_4729.M.Z S R o C M m) (hr : r.Prime) (l : r ≤ R) :
    aux_sym_4729.M.AuxStruct50 (ℱ R) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, aux_sym_10430 D D (r ^ j) (o.mat η)) → aux_sym_7328 m v.V Δ := by
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_27277 (aux_sym_5387 _ _ _ _ o m R z₀)) (aux_sym_4729.M.aux_mem_lem_733 aux_sym_10862 R D.n hr.pos z₀.sd.2.1.1 l z₀.sd.1)) (aux_sym_4729.M.aux_lem_27277 (aux_sym_4729.M.aux_lem_22582 al z₀.eq z₀.sd)))
    fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem aux_lem_2616 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (lv : F.aux_sym_3085) (aux_sym_7513 : idealRingHomDef_3) (aux_sym_7048 : finsetSumDef_22) (aux_sym_8217 : subgroupDef_21) (aux_sym_1168 : aux_sym_10087) (al : aux_sym_4729.M.auxDef_8567 ℱ S) (aux_sym_9439 : aux_sym_4729.M.AuxNs3205 ℱ S) (aux_sym_2103 : aux_sym_4729.M.complexDef_243 ℱ S)
    (aux_sym_2311 : aux_sym_4729.M.coprimeDef_10 ℱ S) (aux_sym_5387 : aux_sym_4729.M.coprimeDef_26 ℱ S) (aux_sym_6972 : aux_sym_4729.M.auxDef_3265 ℱ S) (h_step_39325 : aux_sym_4729.M.auxDef_3736 ℱ S) (aux_sym_9957 : aux_sym_4729.M.auxDef_8135 ℱ S) : aux_sym_4729.M.auxDef_191 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D c 𝔱 R aux_sym_490 n n0 _
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have aux_sym_8675 := aux_sym_490.2.1
  have M0 : 0 < 3 * n := by omega
  have aux_sym_7414 := dvd_mul_right 3 n
  obtain ⟨T, o, m, z₀⟩ := aux_sym_9439.aux_sym_8248 (R := (ℱ R)) rfl (aux_sym_4729.M.aux_lem_30134 aux_sym_490.1) ⟨M0, aux_sym_7414, aux_sym_10862.mul R⟩
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (aux_sym_2103 _ _ _ _ o m _ z₀).1 _ (aux_sym_1168 D c 𝔱 aux_sym_8675).1 (aux_sym_4729.M.aux_lem_25768 aux_sym_490.2.2.1)
  have aux_sym_10513 := xs.aux_sym_138
  obtain ⟨I, -⟩ := m.aux_sym_8220 x
  refine aux_sym_4729.M.of_prime_lem_48 (aux_sym_4729.M.aux_lem_18178 (aux_sym_6972 D _ 𝔱 _ T o m _ aux_sym_490.up z₀) (h_step_39325 D _ 𝔱 _ T o m _ aux_sym_490.up z₀)) fun r _ hr _ ⟨aux_sym_4565, den⟩ => ?_
  have := aux_sym_10862.aux_sym_78 (show 65536 ≤ r by omega)
  choose W _ _ _ aux_sym_4565 using fun U : {U | finrankDef_2 (o.pr x) 𝔱 U} => aux_sym_4565 U U.2 x rfl xs.up I
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_25320 aux_sym_4565) (aux_sym_4729.M.aux_lem_18178 den (mem_of_prime_lem_70 aux_sym_10862 aux_sym_5387 al z₀.up hr le_rfl))) (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_27277 (aux_sym_2103 _ _ _ _ o m _ z₀).2)
    (aux_sym_4729.M.aux_lem_27277 (aux_sym_2311 _ _ _ _ o m _ z₀).2.1)) (aux_sym_4729.M.aux_lem_18178 (aux_sym_9957 D _ 𝔱 _ T o m _ aux_sym_490.up z₀) (aux_sym_4729.M.aux_lem_13102 xs.aux_sym_283))))
    fun p v hp ⟨⟨aux_sym_4565, den, K⟩, ⟨⟨G, aux_sym_1028, op, _, op'⟩, aux_sym_6360⟩, aux_sym_4369, aux_sym_3843⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (aux_sym_2311 _ _ _ _ o m _ z₀).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl aux_sym_3843
  have top : ∀ η ∈ Δ, auxDef_8318 r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.aux_eq_zero_lem_300 D.mem (ext_iff_mulVec.2 fun z => by rw [L.aux_eq_lem_10312, L.aux_iff_lem_1823.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : aux_sym_5046 D.n ℚ → Prop}, (∃ α, auxDef_8318 r (3 * n) U α ∧ Q α) → ∃ j α, aux_sym_10430 D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.aux_iff_lem_1823.2 fun x k => by rw [L.aux_eq_lem_10312, h x k, neg_zero]), e⟩
  have two : ∀ U, finrankDef_2 (o.pr x) 𝔱 U → ∀ A, AuxNs34 m A → m.aux_sym_9612 v.V A → ∀ O O', aux_decl_1001 v o m A O → aux_decl_1001 v o m A O' → (∃ y ∈ D.aux_sym_179 U (o.pr x), y ∈ O) →
      (∃ y ∈ D.aux_sym_179 U (o.pr x), y ∈ O') → ∃ α, auxDef_8318 r (3 * n) U α ∧ aux_sym_79 α (o.pr x) ∈ O ∧ aux_sym_79 α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (aux_sym_2311 _ _ _ _ o m _ z₀).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := aux_sym_10587 aux_sym_1028 K aux_sym_3843 aux_sym_10513 h a ((aux_sym_4565 ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := aux_sym_10587 aux_sym_1028 K aux_sym_3843 aux_sym_10513 h' a' ((aux_sym_4565 ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := aux_sym_7754 K aux_sym_3843 b b' d d' fun t => by
      have i := (aux_sym_7513 T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (aux_sym_4565 ⟨U, rk⟩).2 Δ j j' g f (aux_lem_2089 bot_le b) f' (aux_lem_2089 bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (aux_sym_4565 ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := aux_sym_10587 aux_sym_1028 K₀ aux_sym_3843 aux_sym_10513 (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := aux_sym_10587 aux_sym_1028 K₀ aux_sym_3843 aux_sym_10513 (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := aux_sym_7754 K₀ aux_sym_3843 b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.aux_sym_3628 v.V z → ⟨f, (aux_sym_7048 T m _ p G).1.le b⟩ ∈ m.aux_sym_251 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (aux_sym_8217 T m _ p G).1 f (aux_lem_2089 bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, aux_sym_1573⟩ := G.2
      exact (aux_sym_1573.aux_sym_9431.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, aux_lem_16902 d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := aux_sym_6360 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, aux_decl_1001 v o m m.Γ O → aux_decl_1001 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (aux_lem_2089 l.2.1)
    exact (two U rk A l (aux_sym_4369 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, aux_lem_16902 d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := aux_sym_6360 M 0 cp
  have E := aux_sym_4369 M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := aux_sym_10587 aux_sym_1028 K₀ aux_sym_3843 aux_sym_10513 (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := aux_sym_7754 K₀ aux_sym_3843 b b c c fun t => by
      have b := aux_lem_2089 bot_le (mul_mem b b)
      have := (aux_sym_8217 T m _ p G).1 _ b (((aux_sym_8217 T m _ p G).2 Δ x K₀ (aux_sym_2097 lv is g) aux_sym_3843 den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩
end aux_sym_6671.aux_sym_3000.aux_sym_3159
namespace aux_sym_6671.AuxNs693.AuxNs1340
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 aux_sym_6671.aux_sym_3000.aux_sym_3159
open AuxNs6498 (aux_sym_360 aux_sym_10430 AuxNs104 auxDef_501 auxDef_8790)
variable {D : AuxStruct54} {p M N : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {T : aux_sym_6157} {m : T.aux_sym_6412} {𝔱 : aux_sym_5898 D.n}
theorem aux_lem_22023 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (ta : auxDef_10400) (div : auxDef_9282) (den : auxDef_4243) (aux_sym_939 : aux_sym_3000.aux_sym_7922.auxDef_3080) (aux_sym_10046 : aux_sym_4729.M.aux_sym_8862 ℱ S) (nb : aux_sym_4729.M.aux_sym_4453 ℱ) (tor : aux_sym_4729.M.auxDef_11570 ℱ)
    (gp : aux_sym_4729.M.auxDef_144 ℱ S) (aux_sym_5387 : aux_sym_4729.M.coprimeDef_26 ℱ S) (aux_sym_2103 : aux_sym_4729.M.complexDef_243 ℱ S) : aux_sym_4729.M.AuxNs5946 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D 𝔱 ρ C M T o m R aux_sym_4713 z₀
  obtain ⟨M0, aux_sym_7414, is, _, _⟩ := z₀.aux_sym_6542
  have := aux_sym_10862.aux_sym_78 z₀.sd.1
  have on := aux_sym_4713.1
  obtain ⟨d, x, _, d0, aux_sym_3843, xs, h⟩ := aux_sym_10046 D 𝔱 ρ C M T o m R aux_sym_4713 z₀
  have r' := xs.aux_sym_138
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 aux_sym_7414 is x aux_sym_3843
  refine aux_sym_4729.M.of_prime_lem_48 (gp D 𝔱 ρ C M T o m R aux_sym_4713 z₀) fun r _ hr _ gp => ?_
  have := aux_sym_10862.aux_sym_78 (show 65536 ≤ r by omega)
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_12906 (ℱ R))
    (tor D _ 𝔱 (M * d) (ℱ (ℱ R)) (aux_sym_4713.aux_sym_8675 z₀.sd).up (Nat.mul_pos M0 d0) (aux_sym_10862.mul _))) (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_mem_lem_733 aux_sym_10862 r D.n hr.pos) (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_13102 h)
      (aux_sym_4729.M.aux_lem_13102 (nb D 𝔱 ρ M R z₀.sd aux_sym_4713 z₀.aux_sym_326))) (aux_sym_4729.M.aux_lem_27277 gp)) (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_27277 (aux_sym_5387 D C M T o m R z₀)) (aux_sym_4729.M.aux_lem_27277 (aux_sym_2103 D C M T o m R z₀).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, aux_sym_4428, -, aux_sym_1028, -⟩ Δ y aux_sym_8744 aux_sym_10818 aux_sym_2431
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (of_complex_lem_799 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := ring_hom_exists_lem_2 G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have aux_sym_9982 : ∀ j, aux_sym_9982 m m (δ j)⁻¹ ≤ p + 1 := fun j => (aux_sym_9214.aux_sym_175 hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (aux_lem_5485 D) (mul_one _)
      (Commute.one_left _) (aux_lem_24265 (by simp) (h' j)))
  have cr : ∀ j, aux_sym_2857 m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, aux_sym_1247, aux_sym_2187, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := aux_sym_1398 m (δ j • x)
    have q := aux_sym_4673 (m := m) t (δ j • x) i
    have q' := aux_sym_4673 (m := m) (s j) (δ j • x) i
    rw [aux_sym_2187] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, aux_sym_9982 j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation aux_sym_1247⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← aux_eq_lem_303]
    exact div_mem (r' _) (aux_sym_138 r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ aux_sym_8744 fun j => ⟨aux_lem_24265 (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have aux_sym_9054 := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((aux_sym_8744 η).1 (le a)).1
    refine aux_sym_4428 (fun _ α c k ⟨_, i⟩ => ?_) _ (coprime_of_prime_lem hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : AuxNs6498.aux_sym_79 α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (aux_sym_1028 x').2 (aux_sym_1588 cp x')) g aux_sym_9982 fun j => ⟨(l j).1, aux_sym_939 T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (aux_sym_3843.trans aux_sym_10818.symm)
  refine fun a va => aux_sym_9054 a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, aux_lem_21797 pt aux_sym_2431])
  rwa [T.aux_sym_1126, mul_smul, inv_smul_smul] at this
end aux_sym_6671.AuxNs693.AuxNs1340
namespace aux_sym_6671.aux_sym_3000
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5458 aux_sym_5701 aux_sym_3254 AuxNs4222 AuxNs5212 aux_sym_9369 AuxNs235 auxDef_9 CoprimeStruct2)
theorem aux_lem_19314 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (h_step_29612 : auxDef_3965) (hRA : aux_sym_4497) (h_step_18731 : aux_sym_10087) (h_step_10165 : primeComplexDef_19) (h_step_43713 : aux_sym_4729.M.auxDef_11570 ℱ) (h_step_50311 : aux_sym_4729.M.primeDef_43 ℱ S) (h_step_1052 : aux_sym_4729.M.complexDef_243 ℱ S)
    (h_step_25300 : aux_sym_4729.M.AuxNs3461 ℱ) (h_step_48327 : aux_sym_4729.M.coprimeDef_10 ℱ S) (h_step_4336 : aux_sym_4729.M.auxDef_3463 ℱ S) (h_step_36410 : aux_sym_4729.M.auxDef_3736 ℱ S) : aux_sym_4729.M.auxDef_8135 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D c 𝔱 M T o m R aux_sym_490 z₀
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have aux_sym_9862 := aux_sym_490.2.1
  obtain ⟨r, -, hr, -, l, h_step_6393⟩ := h_step_25300.ex (h_step_36410 D c 𝔱 M T o m R aux_sym_490 z₀) (ℱ R)
  have := aux_sym_10862.mono l
  have h_step_31707 := h_step_50311 D _ M T o m (ℱ (ℱ (ℱ R))) z₀.up c 𝔱 r aux_sym_490.up (h_step_4336 D _ c 𝔱 R rfl aux_sym_490).up hr (by omega) h_step_6393.up
  obtain ⟨x, hxc, xs⟩ := (h_step_1052 D _ M T o m R z₀).1 c (h_step_18731 D c 𝔱 aux_sym_9862).1 aux_sym_490.2.2.1
  have hxQ := xs.aux_sym_138
  have h_step_10688 := (h_step_10165 D c 𝔱 aux_sym_9862).1
  have hL := h_step_48327 D _ M T o m R z₀
  refine aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 h_step_31707 (h_step_43713 D c 𝔱 3 R aux_sym_490 three_pos (by omega))) (aux_sym_4729.M.aux_lem_19645
    (aux_sym_4729.M.aux_lem_22987 (h_step_1052 D _ M T o m R z₀).2 (aux_sym_4729.M.aux_lem_22987 hL.2.1 (aux_sym_4729.M.aux_lem_22987 (hL.2.2 c 𝔱 aux_sym_490) (aux_sym_4729.M.aux_lem_24926 xs.aux_sym_283)))))) ?_
  rintro p v - ⟨⟨hb, ht⟩, hgd, aux_sym_7560, h_step_27671, aux_sym_2202⟩ N j A hN hA
  obtain ⟨δ', aux_sym_5513⟩ := ht _ h_step_10688
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := aux_sym_5513.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_step_29612 T m v.V p hgd.1 x).1 aux_sym_2202
  obtain ⟨s, Φ, h_step_46061, -⟩ := hb δ x I τ aux_sym_5513 hxc hxQ hτ
  obtain ⟨A', hA', h_step_55136, -⟩ := aux_sym_7560 N j hN
  have h_step_41257 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst h_step_41257
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A h_step_46061 h_step_55136 (h_step_27671 N j A δ hN hA aux_sym_5513)
end aux_sym_6671.aux_sym_3000
namespace aux_sym_6671.aux_sym_3000
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv AuxNs104 aux_sym_6058 aux_sym_3395 aux_sym_79 auxDef_8790)
theorem aux_lem_9894 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (h_step_29612 : auxDef_3965) (h_step_21022 : auxDef_1252) (al : aux_sym_4729.M.auxDef_8567 ℱ S) (h_step_50311 : aux_sym_4729.M.primeDef_43 ℱ S) (h_step_1052 : aux_sym_4729.M.complexDef_243 ℱ S) (h_step_25300 : aux_sym_4729.M.AuxNs3461 ℱ)
    (h_step_48327 : aux_sym_4729.M.coprimeDef_10 ℱ S) (h_step_4336 : aux_sym_4729.M.auxDef_3463 ℱ S) (h_step_29960 : aux_sym_4729.M.coprimeDef_26 ℱ S) (h_step_36410 : aux_sym_4729.M.auxDef_3736 ℱ S) (h_step_37207 : aux_sym_4729.M.auxDef_8135 ℱ S) (aux_sym_7630 : aux_sym_4729.M.auxDef_10154 ℱ S) : aux_sym_4729.M.auxDef_1078 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  intro D 𝔱 T o m x R aux_sym_490 z₀ xs m₀ hm₀ aux_sym_2765
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have hxQ := xs.aux_sym_138
  have h_step_37258 := aux_sym_7630 D _ 𝔱 R aux_sym_490 m₀ hm₀ aux_sym_2765
  obtain ⟨r, -, hr, _, l, h_step_34500, h_step_21353⟩ := h_step_25300.ex (aux_sym_4729.M.aux_lem_18178 h_step_37258.2 (h_step_36410 D _ 𝔱 3 T o m R aux_sym_490 z₀)) (ℱ R)
  have := aux_sym_10862.mono l
  have := aux_sym_10862.mul R (a := 3) (c := m₀)
  have h_step_31707 := h_step_50311 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r aux_sym_490.up (h_step_4336 D _ _ 𝔱 R rfl aux_sym_490).up hr (by omega) h_step_21353.up
  have hL := h_step_48327 D _ 3 T o m R z₀
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hR := aux_sym_4729.M.aux_lem_32775 (b := aux_sym_4729.aux_sym_8270 ℱ R) (aux_sym_4729.M.aux_lem_18178 h_step_34500 (aux_sym_4729.M.aux_lem_18178 h_step_31707 (aux_sym_4729.M.aux_lem_18178 (h_step_37207 D _ 𝔱 3 T o m R aux_sym_490 z₀) h_step_21353)))
  refine ⟨r, by omega, hr, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_22987 hR (aux_sym_4729.M.aux_lem_22987 h_step_37258.1 (aux_sym_4729.M.aux_lem_22987 (h_step_1052 D _ 3 T o m R z₀).2
    (aux_sym_4729.M.aux_lem_22987 hL.2.1 (aux_sym_4729.M.aux_lem_22987 (h_step_29960 D _ 3 T o m R z₀) (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22582 al rfl aux_sym_490.1) (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_24926 xs.aux_sym_283) (aux_sym_4729.M.aux_lt_lem_1050 r)))))))) ?_⟩
  rintro p v hp ⟨h_step_37551, hunr, ⟨hgd, h_step_4018, -⟩, aux_sym_7560, hkp, aux_sym_8854, aux_sym_2202, hpr⟩
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := h_step_37551 h1
  have h_step_4636 : aux_sym_6522 v (o.pr x) 𝔱 δ' := of_complex_lem_662 hS2.aux_sym_7902
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_step_4636.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_step_29612 T m v.V p hgd x).1 aux_sym_2202
  obtain ⟨s, Φ, h_step_46061, -⟩ := hb δ x I τ h_step_4636 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, h_step_46061⟩, ?_⟩⟩
  · intro M' A hM' h_step_38963 h_step_21305
    obtain ⟨A', hA', h_step_55136, -⟩ := aux_sym_7560 M' 0 hM'
    refine h_step_21022 T m v.V p hgd A A' h_step_55136 (he M' 0 A' hM' hA') (fun g hg => ?_) h_step_38963
    obtain ⟨γ, hγ, h_step_9361⟩ := (hA' g).1 hg
    exact h_step_21305 g γ (aux_le_lem_834 3 M' hγ.1) h_step_9361
  · intro d g hd h_step_6652
    exact (hkp aux_sym_8854 d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g h_step_6652 g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := aux_sym_8854 d _ _ hdk ((h_step_4018 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (h_step_4018 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl aux_sym_2202⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 hpr.ne), ?_, aux_lem_23298 hq⟩
    rw [pow_succ]
    exact aux_lem_32993 hj hr.pos
end aux_sym_6671.aux_sym_3000
namespace aux_sym_6671.aux_sym_3000.AuxNs4807
open aux_sym_6671.AuxNs462.T
theorem aux_lem_6937 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_3644 : aux_sym_4729.M.auxDef_3777 ℱ) (nm : aux_sym_4729.M.aux_sym_941 ℱ S) (h_step_43293 : aux_sym_4729.M.coprimeDef_6 ℱ S) : aux_sym_4729.M.auxDef_3853 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  classical
  intro D R s₀ aux_sym_10991
  have := aux_sym_10862.aux_sym_78 s₀.1
  obtain ⟨𝔱, b⟩ := (aux_sym_3644 D R s₀).2 aux_sym_10991
  have h := fun p (hp : Nat.Prime p) n => (h_step_43293 D _ 𝔱 _ b).1 p hp (not_le.1 (mt hp.dvd_factorial.2 n))
  have aux_sym_3759 := Nat.factorial_pos (ℱ (ℱ R))
  have l1 := aux_sym_10862.aux_sym_111 (ℱ (ℱ R)) le_rfl
  have := aux_sym_10862.mul (ℱ (ℱ (ℱ R))) (a := 3) (c := (ℱ (ℱ (ℱ R))))
  have aux_sym_1247 := (nm D _ R rfl s₀ 3 aux_sym_4729.M.aux_sym_862).r
  generalize Nat.factorial (ℱ (ℱ R)) = N₀ at h aux_sym_3759 l1
  generalize S.C D = C at h aux_sym_1247 ⊢
  refine ⟨N₀ + C.r 3 + 3, by omega, fun y k η hi ⟨aux_sym_5940, s, s0, hs⟩ => ?_⟩
  have := hi.2.1
  let a : Fin (C.r 3) → k := fun i => ⟨s * C.θ 3 y i, (hs i).1⟩
  let F := Finset.univ.filter fun i => C.θ 3 y i ≠ 0
  have aux_sym_3044 : ((∏ i ∈ F, a i : k) : ℂ) = ∏ i ∈ F, s * C.θ 3 y i := map_prod k.val a F
  obtain ⟨r, aux_sym_6612, aux_sym_8370, aux_sym_5652⟩ := aux_sym_2804 k (∏ i ∈ F, a i) (Finset.prod_ne_zero_iff.2 fun i m z =>
    mul_ne_zero s0 (Finset.mem_filter.1 m).2 (congrArg Subtype.val z)) (by rw [aux_sym_3044]; exact IsIntegral.prod _ fun i _ => (hs i).2.1)
    (B := Real.exp η ^ C.r 3) fun σ => by
      rw [aux_sym_3044, map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hs i).2.2 σ).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (Real.one_le_exp aux_sym_5940) (F.card_le_univ.trans (Fintype.card_fin _).le)
  refine ⟨N₀ * r, mul_pos aux_sym_3759 aux_sym_6612, ?_, fun N q O σ u N' q' nd al lt aux_sym_8025 _ mk => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 aux_sym_3759.ne') (Nat.cast_ne_zero.2 aux_sym_6612.ne')]
    refine (add_le_add (Real.log_le_self N₀.cast_nonneg) ((Real.log_le_log (Nat.cast_pos.2 aux_sym_6612) aux_sym_8370).trans_eq ?_)).trans (aux_sym_4440 _ _ _ aux_sym_5940)
    rw [Real.log_pow, Real.log_pow, Real.log_exp]
  have aux_sym_5355 := (C.base 3 three_pos dvd_rfl).1.model
  have u1 : ∀ i, C.θ 3 y i ≠ 0 → O.valuation (s * C.θ 3 y i) = 1 := fun i z => aux_lem_14696 O F _ (fun i => (hs i).2.1)
    (by rw [← aux_sym_3044]; exact aux_sym_5652 O (aux_eq_lem_5114 O q' lt fun d => nd (d.mul_left _))) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
  obtain ⟨i, z⟩ := Function.ne_iff.1 (aux_sym_5355.ne y hi.1)
  obtain ⟨T, t, aux_sym_3795⟩ := aux_sym_5355.aux_sym_4076 y hi.1
  have w : ∀ j, O.valuation (C.θ 3 y j / C.θ 3 y i) = O.valuation (s * C.θ 3 y j) := fun j => by
    rw [← mul_div_mul_left _ _ s0, map_div₀, u1 i z, div_one]
  exact (h q q' (fun d => nd (d.mul_right _)) O lt lt N ⟨N', al⟩ k σ y u hi.2.2.2 (fun x m c => aux_sym_8025 x m (c.restrictScalars ℚ))
    ⟨i, hi.1, z, fun j => (O.valuation_le_one_iff _).1 ((w j).trans_le ((O.valuation_le_one_iff _).2 (aux_lem_19358 O (hs j).2.1))), T, t,
      fun j m => (w j).trans (u1 j (Finset.prod_ne_zero_iff.1 aux_sym_3795 j m))⟩ mk).1
end aux_sym_6671.aux_sym_3000.AuxNs4807
