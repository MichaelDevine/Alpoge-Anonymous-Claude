import Proofs.MvPolynomial.MvpolyMatrixRingHom11
import Proofs.Matrix.MatrixRingHomComplexIff
import Proofs.NumberField.NumberFieldMatrixDetEq4
import Proofs.Submodule.SubmoduleSubgroupComplexEq

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix SchemeGaloisNs

open CategoryTheory in
private theorem ring_hom_alg_hom_eq_lem_49 {K : AuxStruct297} (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) :
    ∃ φ : SchemeGaloisNs.aux_sym_34 (e '' K) →* Module.End ℤ (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))),
      ∀ σ P, (φ σ P).aux_decl_92 = schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92 :=
  ⟨{ toFun σ := (aux_sym_3628.map A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (by
       change AuxNs372.schemeRingHomDef_27 (RingHom.id ℂ) ≫ P.aux_decl_92 = _
       simp [AuxNs372.schemeRingHomDef_27]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (by
       change AuxNs372.schemeRingHomDef_27 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.aux_decl_92 =
         AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 (τ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92
       simp [AuxNs372.schemeRingHomDef_27]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem linear_map_ring_hom_iff_of_number_field_lem (K : AuxStruct297) [NumberField K] {e : aux_sym_4014 →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : aux_sym_1701.AuxNs104 e Λ f) (aux_sym_940 : ∀ σ : SchemeGaloisNs.aux_sym_34 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : AuxNs4256 K) (F : AuxNs4899 A e g) (c : AuxNs6103 A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, AuxNs352 e y (f z) → ∃ P, aux_sym_3628.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : AuxStruct92 A) y z, aux_sym_3628.map A e rfl P = F.exp (T z) → (c.AuxNs2941 P.aux_decl_92 y ↔ AuxNs352 e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z', (F.exp (T z')).aux_decl_92 = schemeRingHomDef_27 σ ≫ (F.exp (T z)).aux_decl_92 →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.aux_lem_16956 K fun σ hσ => by
    let τ : SchemeGaloisNs.aux_sym_34 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine aux_exists_lem_478 tor (aux_sym_940 τ).2 (fun w => ?_) (aux_sym_940 τ).1
    obtain ⟨z, a, q⟩ := (aux_sym_940 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (aux_sym_1701.ne_zero_of_complex_lem_57 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((aux_lem_23764 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.aux_sym_3151, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.aux_sym_3431 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (aux_sym_1701.AuxStruct9.aux_sym_6738.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := aux_sym_1701.AuxStruct9.aux_sym_6738.aux_sym_188 c (algebraMap K aux_sym_4014) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := aux_sym_1701.aux_lem_462 B e ((AuxNs372.aux_sym_3628.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := aux_sym_1701.AuxStruct9.aux_sym_6738.map c σ (hu.co z)
    obtain ⟨a, ha⟩ := (hu.co z').smul.1 (show c.aux_sym_6738 (u z').aux_decl_92 _ from (congrArg (c.aux_sym_6738 · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem AuxNs5881.AuxNs91.aux_lem_6967 {K : AuxStruct297} [NumberField K] {g k m n q R : ℕ} {c : AuxNs5881 g k m} {ζ : aux_sym_4014}
    (v : c.AuxNs91 K n) (aux_sym_3124 : c.AuxNs3805 ζ q R) {e : aux_sym_4014 →+* ℂ} (he : e ζ = ex (1 / (aux_sym_608 g k : ℂ) ^ 2)) :
    ∃ (A : AuxNs4256 K) (F : AuxNs4899 A e g) (Y : AuxNs852 g q m _ _),
      c.AuxNs566 A ∧ F.AuxNs3886 Y ∧ Y.AuxNs1323 e c := by
  have k₀ := v.ne_zero
  have M₀ : aux_sym_608 g k ≠ 0 := by
    unfold aux_sym_608 auxDef_1742
    positivity
  obtain ⟨Ω, κ, h_step_54887, aux_sym_6518, table⟩ := aux_sym_3124.table.aux_lem_14200 M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : aux_decl_185 (aux_sym_608 g k) (up (0 : aux_sym_6119 (Fin g) (16 * k * aux_sym_608 g k))) = 0 :=
    (congrArg _ aux_eq_zero_lem_1117).trans (smul_zero _)
  have hy (b) : AuxNs4304.aux_sym_1156 8 Ω b = κ * e (c.aux_sym_1156 b) := by
    obtain ⟨b', q⟩ := aux_eq_lem_7988 (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, aux_eq_lem_13289 h_step_54887, aux_sym_79, aux_eq_zero_lem_719, zero_add, aux_sym_10726 b', q,
      show aux_sym_5846 ((2 * k) • up b) = (2 * k) • aux_sym_5846 (up b) from map_nsmul (auxDef_1591 g) _ _, AuxNs4304.aux_sym_1156, aux_sym_10726]
    simp only [Complex.ofReal_zero, mul_zero, aux_eq_lem_5043, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := auxDef_6744 h_step_54887 k₀ (L := c.aux_decl_422) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.complex_ne_zero_of_submodule_lem aux_sym_6518 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show AuxNs4304.aux_sym_1156 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ aux_sym_6518]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.aux_sym_2770.trans (by
      simp only [c.aux_iff_lem_881 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.aux_exists_lem_33
  have cone := @h.aux_iff_lem_1772 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_step_54887.aux_lem_29120
  have aux_sym_7083 : AuxNs352 e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : SchemeGaloisNs.aux_sym_34 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, aux_sym_3431, coord, conj⟩ := linear_map_ring_hom_iff_of_number_field_lem K tor
    fun σ => ⟨aux_sym_7083.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.aux_sym_1762.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.aux_sym_1762.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have aux_sym_1139 : Function.Surjective j := F.exp_fld_19.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans aux_sym_3124.dvd
  have exponent (l) : j (q • aux_sym_5846 l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := aux_sym_27 (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show up (0 : aux_sym_6119 (Fin g) k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, aux_sym_3124.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (auxDef_1591 g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := aux_sym_280.matrixComplexDef_202 h_step_54887 (left_ne_zero_of_mul (hr ▸ k₀)) j aux_sym_1139 (fun a ha => X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.AuxNs431 G ↔ X.AuxNs431 G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := ring_hom_alg_hom_eq_lem_49 A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i => (theta.2 (s.isTheta i)).aux_sym_2455 σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.aux_sym_2770)
      (aux_lem_12097 _ _ _ _ X _ (theta.1 (aux_sym_280.aux_lem_14317 b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 aux_sym_7083, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ := conj σ.1 (P a) (P a') ((congrArg aux_sym_3628.aux_decl_92 q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (aux_sym_5201 Ω a) = _ from hb, show f (aux_sym_5201 Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have aux_sym_4531 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.aux_sym_4531, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := aux_sym_1139 (aux_sym_3628.map A e rfl Q)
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
