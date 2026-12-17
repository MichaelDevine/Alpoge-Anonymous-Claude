import Proofs.Scheme.SchemeNumberFieldMatrixEq2
import Proofs.LinearMap.LinearMapSubgroupComplexEq
import Proofs.Matrix.MatrixRingHomComplexEq7
import Proofs.MvPolynomial.MvpolyRingHomComplexExists

namespace AuxNs4304

open SchemeGaloisNs AuxNs2092.K CategoryTheory AlgebraicGeometry

variable {K : AuxStruct297} [NumberField K] {A A' : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k : ℕ} {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : aux_sym_280 g k C Γ}
  {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem aux_sym_280.AuxNs6188.tor (h : X.AuxNs6188 ψ f Λ)
    (aux_sym_4310 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) : aux_sym_1701.AuxNs104 e Λ f := by
  obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => eq_of_ring_hom_complex_lem_75 e
    (aux_sym_4310 i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem aux_sym_280.AuxNs6188.aux_sym_114 (h : X.AuxNs6188 ψ f Λ) (s : X.AuxNs3886 ψ) {σ : Γ} {n : ℕ} (n₀ : n ≠ 0) {a a' : V (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : aux_sym_1701.complexDef_472 f σ.1 (aux_sym_5201 X.Ω a) (aux_sym_5201 X.Ω a') := by
  obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (aux_sym_5201 X.Ω (n • b')) (aux_sym_5201 X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul, sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.aux_sym_2455 σ i n b b' n₀ (by rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem aux_sym_280.AuxNs6188.aux_exists_lem_590 (h : X.AuxNs6188 ψ f Λ) (s : X.AuxNs3886 ψ) (tor : aux_sym_1701.AuxNs104 e Λ f) (σ : Γ) :
    ∃ φ, aux_sym_1701.complexDef_558 (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
  obtain ⟨γ, hγ⟩ := AuxNs2092.eq_of_ring_hom_lem_184 e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧ X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine aux_sym_4240.aux_sym_2264.exists_of_complex_lem_6 tor (fun x => (hγ x).symm) (fun z n n₀ m => ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.aux_sym_114 s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.aux_sym_114 s n₀ ha ha', h.aux_sym_114 s n₀ hb hb', h.aux_sym_114 s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem aux_lem_5303 [Fintype ι] (frames : numberFieldRingHomComplexDef_13) (linear : AuxNs128) {F : AuxNs4899 A e g}
    {X : aux_sym_280 g k _ _} (cover : F.AuxNs151 X) {ψ : ι → V (Fin g) → ℂ} {f Λ} (s : X.AuxNs3886 ψ) (h : X.AuxNs6188 ψ f Λ)
    (aux_sym_4310 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : AuxNs4256 K) (c : AuxNs6103 A'.X ι), AuxNs6453 A A' ∧
      (∀ y : ι → aux_sym_4014, (e ∘ y = fun i => ψ i 0) → c.AuxNs2941 (0 : AuxStruct92 A').aux_decl_92 y) ∧
      ∀ y : ι → aux_sym_4014, (∃ P : AuxStruct92 A', c.AuxNs2941 P.aux_decl_92 y) ↔ y ≠ 0 ∧ ∃ z, ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) aux_sym_4310
  obtain ⟨B, c, u, hu⟩ := tor.aux_lem_16956 K fun σ hσ =>
    h.aux_exists_lem_590 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.exp_fld_19.1, F'.exp_fld_19.2, F'.exp_fld_19.3, F'.exp_fld_19.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (aux_sym_5201 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → aux_sym_4014) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : AuxNs372.AuxStruct92 B, c.aux_sym_6738 Q.aux_decl_92 y ∧ AuxNs372.aux_sym_3628.map B e rfl Q = u z := fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ := aux_sym_1701.AuxStruct9.aux_sym_6738.aux_sym_188 c (algebraMap K aux_sym_4014) e (P := (u z).hom) ((hu.co z).smul.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, AuxNs372.aux_sym_3628.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.aux_sym_3151, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    linear.aux_lem_19266 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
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
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 := aux_sym_1701.aux_lem_462 B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (AuxNs372.aux_sym_3628.map B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).smul.1 (aux_sym_1701.AuxStruct9.aux_sym_6738.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end AuxNs4304
