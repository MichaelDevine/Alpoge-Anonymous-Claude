import Proofs.Scheme.SchemeNumberFieldMvpoly
import Proofs.Submodule.SubmoduleLinearMapSubgroup
import Proofs.NumberField.NumberFieldMatrixDetNeZero3
import Proofs.Scheme.SchemeNumberFieldRingHom
import Proofs.Matrix.MatrixSubmoduleSubgroupEq3
import Proofs.NumberField.NumberFieldMatrixRingHom3

namespace AuxNs4304

open SchemeGaloisNs AuxNs2092.K CategoryTheory AlgebraicGeometry Matrix

variable {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k : ℕ} {ι : Type} {F : AuxNs4899 A e g}
  {X : aux_sym_280 g k (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) (SchemeGaloisNs.aux_sym_34 (e '' K))}

private theorem AuxNs4899.AuxNs151.aux_eq_lem_14683 (cover : F.AuxNs151 X) {σ : SchemeGaloisNs.aux_sym_34 (e '' K)} {s : AuxNs181 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : AuxStruct92 A, n • P = 0 → s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, aux_sym_3628.map A e rfl P = y :=
    AuxNs372.eq_of_ring_hom_alg_hom_lem_50 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (AuxNs372.aux_lem_16877 aux_sym_1701.aux_sym_199) rfl n₀ hy
  refine aux_sym_3628.ext ?_
  conv_rhs => rw [← h P (AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) e rfl
    ((map_nsmul (aux_sym_3628.map A e rfl) n P).trans (hy.trans (map_zero (aux_sym_3628.map A e rfl)).symm)))]
  rw [cover.2]
  change schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_27 e ≫ P.aux_decl_92 = schemeRingHomDef_27 e ≫ schemeRingHomDef_27 (s.1 : aux_sym_4014 →+* aux_sym_4014) ≫ P.aux_decl_92
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (schemeRingHomDef_27 · ≫ P.aux_decl_92) (RingHom.ext hs)

private theorem AuxNs4899.AuxNs151.alg_hom_exists_of_complex_lem [Fintype ι] (cover : F.AuxNs151 X) {ψ : ι → V (Fin g) → ℂ}
    (s : X.AuxNs3886 ψ) : ∃ (B : AuxNs4256 K) (c : AuxNs6103 B.X ι) (u : V (Fin g) →+ aux_sym_3628 B (e.comp (algebraMap K aux_sym_4014))),
      AuxNs6453 A B ∧ Function.Surjective u ∧ ∀ a, c.AuxNs2941 (u a).aux_decl_92 (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.aux_exists_lem_33
  have aux_sym_4310 (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ := aux_mem_lem_2754 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.aux_sym_2455
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).aux_sym_3559 n₀ (fun y => cover.aux_eq_lem_14683 (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) aux_sym_4310
  obtain ⟨B, c, u, hu⟩ := tor.aux_lem_16956 K fun σ hσ =>
    h.aux_exists_lem_590 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((aux_lem_23764 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (aux_sym_5201 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.aux_sym_3151, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom, aux_lem_28313.aux_lem_19266 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := aux_sym_2950.T.aux_lem_5192 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.aux_sym_7594 (g := γ) hσ (hQ'.trans ha') _).2 (h.aux_sym_114 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (aux_sym_3628.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ schemeRingHomDef_27 e ≫ Q.aux_decl_92 = schemeRingHomDef_27 e ≫ schemeRingHomDef_27 (γ.1 : aux_sym_4014 →+* aux_sym_4014) ≫ Q.aux_decl_92
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (schemeRingHomDef_27 · ≫ Q.aux_decl_92) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).smul.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem aux_lem_20356 : numberFieldSubmoduleRingHomDef := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := exists_of_number_field_ring_hom_lem A e
  obtain ⟨Y, law⟩ := X.aux_exists_lem_209
  have fix {σ : SchemeGaloisNs.aux_sym_34 (e '' K)} {s : AuxNs181 K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : AuxStruct92 A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) : Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.fld_2272 σ a a).2 (cover.aux_eq_lem_14683 hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_14763, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ => (AuxNs372.aux_sym_2639.finset_eq_lem_165 (AuxNs372.aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := aux_sym_2950.T.eq_of_ring_hom_complex_lem_51 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : AuxNs181 K := ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1
        ((AuxNs372.AuxNs79.aux_iff_lem_249 ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form aux_sym_2770 fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, aux_sym_1139, co⟩ := AuxNs4899.AuxNs151.alg_hom_exists_of_complex_lem (F := F) (X := X.aux_sym_226 t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [complex_eq_lem_304, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.aux_sym_2293 t₀ form aux_sym_2770 fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, aux_sym_1139.comp fun a => ⟨_, aux_eq_lem_1453 t₀ a⟩, fun a => ?_⟩
  change c.AuxNs2941 (u (t • a)).aux_decl_92 _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), aux_eq_lem_1453 s₀] using co (t • a)

end AuxNs4304
