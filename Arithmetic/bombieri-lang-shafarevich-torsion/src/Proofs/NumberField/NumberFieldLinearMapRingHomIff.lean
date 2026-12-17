import Proofs.MvPolynomial.MvpolyRingHomComplexEq
import Proofs.Matrix.MatrixSubmoduleAlgHomExists
import Proofs.Scheme.SchemeNumberFieldRingHom

namespace AuxNs4304

open SchemeGaloisNs

theorem linear_map_complex_iff_of_number_field_lem (K : AuxStruct297) [NumberField K] {e : aux_sym_4014 →+* ℂ} {g m : ℕ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : AuxNs1173 f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, AuxNs352 e y (f z))
    (aux_sym_940 : ∀ σ : SchemeGaloisNs.aux_sym_34 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : AuxNs4256 K) (F : AuxNs4899 A e g) (c : AuxNs6103 A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, AuxNs352 e y (f z) → ∃ P, aux_sym_3628.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : AuxStruct92 A) y z, aux_sym_3628.map A e rfl P = F.exp (T z) → (c.AuxNs2941 P.aux_decl_92 y ↔ AuxNs352 e y (f z))) ∧
        ∀ (P : AuxStruct92 A) (y : Fin m → aux_sym_4014) (s : AuxNs181 K), c.AuxNs2941 P.aux_decl_92 y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : aux_sym_1701.AuxNs104 e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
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
    fun P y s (k : c.aux_sym_6738 P.aux_decl_92 y) => ?_⟩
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
  · have k' : c.aux_sym_6738 (s • P).aux_decl_92 fun i => s.1 (y i) := aux_sym_1701.AuxStruct9.aux_sym_6738.map c (s.1 : aux_sym_4014 →+* aux_sym_4014) k
    refine ⟨fun q i j => ?_, fun q => aux_sym_1701.AuxStruct9.aux_sym_6738.ext c (P := (s • P).hom) (Q := P.hom) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.smul.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.smul.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero), funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end AuxNs4304
