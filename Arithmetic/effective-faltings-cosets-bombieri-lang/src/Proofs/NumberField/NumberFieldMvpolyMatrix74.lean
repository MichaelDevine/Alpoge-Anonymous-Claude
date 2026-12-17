import Proofs.Scheme.SchemeNumberFieldMvpolyMem
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero4
import Proofs.NumberField.NumberFieldMvpolyMatrix79

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : AuxNs852 g q m C Γ} {Y' : AuxNs852 g q m' C' Γ}

noncomputable def aux_sym_280.matrixComplexDef_202 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs628 Ω) (q₀ : q ≠ 0)
    (j : auxDef_5114 (Fin g) →+ C)
    (aux_sym_1139 : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l,
      a = aux_sym_1429 l) (exponent : ∀ l, j (q • aux_sym_1429 l) = 0) :
    aux_sym_280 g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  aux_sym_5808 := h
  ne_zero := q₀
  surjective := aux_sym_1139
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨matrixComplexDef_110 Ω, h.aux_lem_17611, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • aux_sym_1429 l = aux_sym_1429 (16 • l) from (map_nsmul (auxDef_1591 g) 16 l).symm]
      refine (h.complex_eq_lem_72 _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem aux_iff_lem_1584 {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem eval_of_mvpoly_lem_5 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ)
    (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem mvpoly_complex_eq_lem_16 (w : (Fin d → Fin m) → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ =>
    IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _,
      fun x => by simp⟩

theorem AuxNs6881 {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) :
    ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := AuxNs401.complex_sum_lem_15 _ Q h
  exact ⟨w, fun x => by simp⟩

theorem aux_ne_zero_lem_364 (k₀ : k ≠ 0) : aux_sym_608 g k ≠ 0 := by
  unfold aux_sym_608 auxDef_1742
  positivity

namespace AuxNs852

theorem aux_ne_zero_lem_1044 (a : auxDef_5114 (Fin g)) : Y.aux_sym_9165 a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.aux_sym_2293.aux_exists_lem_33
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem complex_iff_lem_5 {a b : auxDef_5114 (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.aux_sym_9165 a i = c * Y.aux_sym_9165 b i := by
  obtain ⟨f, Λ, h⟩ := Y.aux_sym_2293.aux_exists_lem_33
  obtain ⟨P, hP⟩ := Y.cover.aux_sym_5808.complex_eq_lem_496
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i =>
    ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem complex_iff_lem_9 {σ : Γ} {a b : auxDef_5114 (Fin g)} :
    Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.aux_sym_9165 a i) = c * Y.aux_sym_9165 b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => aux_ne_zero_lem_1044 a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (complex_iff_lem_5.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def auxDef_4250 (l : auxDef_13180 g k) : auxDef_5114 (Fin g) :=
  (16 : ℝ)⁻¹ • aux_decl_185 (aux_sym_608 g k) (auxDef_12637 l)

theorem AuxNs1323.aux_sym_9165 {e : aux_sym_7787 →+* ℂ} {c : AuxNs5881 g k m} (h : Y.AuxNs1323 e c) (l i) :
    Y.aux_sym_9165 (auxDef_4250 l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (aux_eq_lem_1453 (n := 16) (by decide) _)).trans (h i l)

theorem aux_eq_lem_3113 (k₀ : k ≠ 0) (hq : q ∣ k) {l : auxDef_13180 g k} {x t}
    (h : auxDef_12637 l = x + (16 * k * aux_sym_608 g k) • t) :
    Y.cover.map (auxDef_4250 l) = Y.cover.map (((16 * aux_sym_608 g k : ℕ) : ℝ)⁻¹ • aux_sym_1429
      x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (aux_sym_608 g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (aux_ne_zero_lem_364 k₀)
  have e : auxDef_4250 l = ((16 * aux_sym_608 g (q * r) : ℕ) : ℝ)⁻¹ • aux_sym_1429 x +
    r • q • aux_sym_1429 t := by
    rw [auxDef_4250, aux_decl_185, h, aux_eq_lem_5877,
      show aux_sym_1429 (_ • t) = _ • aux_sym_1429 t from map_nsmul (auxDef_1591 g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem aux_eq_lem_2657 (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * aux_sym_608 g k) • P = 0) :
    ∃ l : auxDef_13180 g k, Y.cover.map (auxDef_4250 l) = P := by
  have M₀ := aux_ne_zero_lem_364 (g := g) k₀
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := aux_eq_lem_2996 (m := 16 * k * aux_sym_608 g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show auxDef_12637 (0 : auxDef_13180 g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (aux_eq_lem_3113 k₀ hq (x := x) (t := -t) (by
    rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end AuxNs852

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5197 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

open CategoryTheory in
private theorem ring_hom_alg_hom_eq_lem_49 {K : intermediateFieldDef_13} (A : SchemeStruct7 K) (e : aux_sym_7787 →+* ℂ) :
    ∃ φ : ringHomSubgroupDef (e '' K) →* Module.End ℤ (AuxNs3789 A (e.comp (algebraMap K aux_sym_7787))),
      ∀ σ P, (φ σ P).schemeRingHomDef = schemeRingHomDef_6 (σ.1 : ℂ →+* ℂ) ≫ P.schemeRingHomDef :=
  ⟨{ toFun σ :=
    (AuxNs3789.ringHomDef_94 A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z =>
    σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => AuxNs5425.ext (A := AuxNs4048.auxDef_3296 A) (by
       change schemeRingHomDef_28 (RingHom.id ℂ) ≫ P.schemeRingHomDef = _
       simp [schemeRingHomDef_28]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => AuxNs5425.ext (A := AuxNs4048.auxDef_3296 A) (by
       change schemeRingHomDef_28 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemeRingHomDef =
         schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_28 (τ.1 : ℂ →+* ℂ) ≫ P.schemeRingHomDef
       simp [schemeRingHomDef_28]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem linear_map_ring_hom_iff_of_number_field_lem (K : intermediateFieldDef_13) [NumberField K] {e : aux_sym_7787 →+* ℂ}
    {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : AuxNs1904 e Λ f) (aux_sym_940 : ∀ σ : ringHomSubgroupDef
      (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : SchemeStruct7 K) (F : AuxNs4899 A e g) (c : AuxNs6103 A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, AuxNs352 e y (f z) → ∃ P,
        AuxNs3789.ringHomDef_94 A e rfl P = F.exp (T z)) ∧
        (∀ (P : algHomDef_172 A) y z, AuxNs3789.ringHomDef_94 A e rfl P = F.exp (T z) →
          (c.AuxNs2941 P.schemeRingHomDef y ↔ AuxNs352 e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z',
          (F.exp (T z')).schemeRingHomDef = schemeRingHomDef_6 σ ≫ (F.exp (T z)).schemeRingHomDef →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.alg_hom_exists_of_complex_lem K fun σ hσ => by
    let τ : ringHomSubgroupDef (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine aux_exists_lem_478 tor (aux_sym_940 τ).2 (fun w => ?_) (aux_sym_940 τ).1
    obtain ⟨z, a, q⟩ := (aux_sym_940 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (ne_zero_of_complex_lem_75 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : auxDef_10826 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_complex_eq_lem_4 tor).trans (by simp)
  obtain ⟨F⟩ := ((aux_lem_23764 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.complex_eq_of_alg_hom_lem_2 tor (w := F.exp) ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.aux_sym_3151, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.complex_iff_lem_82 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).iff_of_scheme_lem_14.1 (AuxNs1505.AuxNs3792.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      AuxNs1505.AuxNs3792.aux_sym_188 c (algebraMap K aux_sym_7787) e (P := (u z).aux_sym_4280)
      ((hu.co z).iff_of_scheme_lem_14.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      injective_of_ring_hom_complex_lem_3 B e ((AuxNs5425.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := AuxNs1505.AuxNs3792.map c σ (hu.co z)
    obtain ⟨a, ha⟩ :=
      (hu.co z').iff_of_scheme_lem_14.1 (show c.AuxNs3792 (u z').schemeRingHomDef _ from (congrArg
      (c.AuxNs3792 · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem AuxNs5881.AuxNs91.aux_lem_6967 {K : intermediateFieldDef_13} [NumberField K] {g k m n q R : ℕ}
    {c : AuxNs5881 g k m} {ζ : aux_sym_7787}
    (v : c.AuxNs91 K n) (aux_sym_3124 : c.AuxNs3805 ζ q R) {e : aux_sym_7787 →+* ℂ}
      (he : e ζ = complexExpDef_7 (1 / (aux_sym_608 g k : ℂ) ^ 2)) :
    ∃ (A : SchemeStruct7 K) (F : AuxNs4899 A e g) (Y : AuxNs852 g q m _ _),
      c.AuxNs566 A ∧ F.AuxNs3886 Y ∧ Y.AuxNs1323 e c := by
  have k₀ := v.ne_zero
  have M₀ : aux_sym_608 g k ≠ 0 := by
    unfold aux_sym_608 auxDef_1742
    positivity
  obtain ⟨Ω, κ, h_step_54887, aux_sym_6518, table⟩ :=
    aux_sym_3124.table.aux_lem_14200 M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : aux_decl_185 (aux_sym_608 g k)
    (auxDef_12637 (0 : auxDef_246 (Fin g) (16 * k * aux_sym_608 g k))) = 0 :=
    (congrArg _ aux_eq_zero_lem_1519).trans (smul_zero _)
  have hy (b) : AuxNs4304.aux_sym_1156 8 Ω b = κ * e (c.aux_sym_1156 b) := by
    obtain ⟨b', q⟩ := aux_eq_lem_14530 (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, aux_eq_lem_15779 h_step_54887, aux_decl_655, aux_eq_zero_lem_1142,
      zero_add, aux_eq_lem_14743 b', q,
      show aux_sym_1429 ((2 * k) • auxDef_12637 b) = (2 * k) • aux_sym_1429
        (auxDef_12637 b) from map_nsmul (auxDef_1591 g) _ _, AuxNs4304.aux_sym_1156,
        aux_eq_lem_14743]
    simp only [Complex.ofReal_zero, mul_zero, aux_eq_lem_15405, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := auxDef_6744 h_step_54887 k₀ (L := c.aux_decl_422) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.complex_ne_zero_of_submodule_lem aux_sym_6518 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show AuxNs4304.aux_sym_1156 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ aux_sym_6518]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.aux_sym_2770.trans (by
      simp only [c.aux_iff_lem_881 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.aux_exists_lem_33
  have cone := @h.aux_iff_lem_1772 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_step_54887.complex_eq_lem_496
  have aux_sym_7083 : AuxNs352 e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : ringHomSubgroupDef (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, aux_sym_3431, coord, conj⟩ := linear_map_ring_hom_iff_of_number_field_lem K tor
    fun σ => ⟨aux_sym_7083.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.aux_sym_1762.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.aux_sym_1762.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have aux_sym_1139 : Function.Surjective j := F.exp_fld_19.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans aux_sym_3124.dvd
  have exponent (l) : j (q • aux_sym_1429 l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := aux_eq_lem_2996 (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show auxDef_12637 (0 : auxDef_246 (Fin g) k) = 0 from rfl, zero_add, zero_add,
      natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, aux_sym_3124.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (auxDef_1591 g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := aux_sym_280.matrixComplexDef_202 h_step_54887 (left_ne_zero_of_mul (hr ▸ k₀)) j aux_sym_1139 (fun a ha =>
    X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.AuxNs431 G ↔ X.AuxNs431 G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := ring_hom_alg_hom_eq_lem_49 A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i =>
    (theta.2 (s.isTheta i)).aux_sym_2455 σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.aux_sym_2770)
      (aux_lem_12097 _ _ _ _ X _ (theta.1 (aux_sym_280.aux_lem_14317 b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 aux_sym_7083, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ :=
      conj σ.1 (P a) (P a') ((congrArg AuxNs3789.schemeRingHomDef q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (matrixComplexDef_131 Ω a) = _ from hb, show f (matrixComplexDef_131 Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have aux_sym_4531 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.aux_sym_4531, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := aux_sym_1139 (AuxNs3789.ringHomDef_94 A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (aux_sym_4531 y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (aux_sym_4531 y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : AuxNs352 e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (aux_sym_3431 _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end AuxNs4304

end
