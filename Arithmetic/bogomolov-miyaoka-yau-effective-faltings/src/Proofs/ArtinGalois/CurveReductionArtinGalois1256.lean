module
public import Proofs.ArtinGalois.CurveReductionSubmodule2

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open IntermediateField Module ArtinGaloisNs1868.V ArtinGaloisNs2170

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsGalois F k] [CharZero F]

private def artinGaloisDef_1256 (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : CoreArithmeticNs226 k L) : CoreArithmeticNs226 k L :=
  ⟨P.1.comap (φ : L →+* L), fun g => by
      obtain ⟨f, hf⟩ := P.2.1 g
      exact ⟨φ.symm f, by simp [hf]⟩,
    fun a ha => by simpa [hφ] using P.2.2 (s a) ((map_ne_zero s).2 ha)⟩

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem artin_galois_eq_lem_9840 (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : CoreArithmeticNs226 k L) (f : L) :
    (artinGaloisDef_1256 φ s hφ P).nat_deg_exists_lem f = P.nat_deg_exists_lem (φ f) := rfl

omit [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem artin_galois_eq_lem_7492 {x : L} (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k L) :
    artinGaloisDef_216 k x P = -P.nat_deg_exists_lem (matrixLinearDef_196 k x P.u) := by
  have h := artin_galois_eq_lem_5720 hx (artin_galois_exists_lem_894 P) x
  rw [artin_galois_eq_lem_9070 hx] at h
  have ha : matrixLinearDef_196 k x P.u ≠ 0 := left_ne_zero_of_mul_eq_one h.symm
  have hb : matrixLinearDef_196 k P.u x ≠ 0 := right_ne_zero_of_mul_eq_one h.symm
  have e := congrArg P.nat_deg_exists_lem h
  rw [P.artin_galois_ne_zero_lem_4 ha hb, ← map_one (algebraMap k L), P.artin_galois_ne_zero_lem_566] at e
  rw [artinGaloisDef_216]
  linarith

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem artin_galois_eq_lem_7746 {x : K} (hsep : IsDerivCoeffExistsPred2 k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (f : L) :
    matrixLinearDef_196 k (algebraMap K L x) (φ f) = φ (matrixLinearDef_196 k (algebraMap K L x) f) := by
  set d := matrixLinearDef_196 k (algebraMap K L x)
  have hs : ∀ c, φ.symm (algebraMap k L (s c)) = algebraMap k L c := fun c => by
    rw [AlgEquiv.symm_apply_eq, hφ]
  let D : L →ₗ[k] L :=
    { toFun := fun f => φ.symm (d (φ f))
      map_add' := fun a b => by simp
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, hφ, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hs, ← Algebra.smul_def] }
  let D' : Derivation k L L := Derivation.mk' D fun a b => by
    simp [D, Derivation.leibniz, smul_eq_mul]
  have h1 : D' (algebraMap K L x) = 1 := by
    simp [D', D, d, AlgEquiv.commutes, artin_galois_eq_lem_9070 hsep]
  have e := congrArg (fun δ : Derivation k L L => δ f) (artin_galois_eq_lem_10390 hsep D')
  simp only [h1, one_smul] at e
  exact (AlgEquiv.symm_apply_eq φ).mp e

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem artin_galois_eq_lem_2888 {x : K} (hsep : IsDerivCoeffExistsPred2 k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : CoreArithmeticNs226 k L) :
    artinGaloisDef_216 k (algebraMap K L x) (artinGaloisDef_1256 φ s hφ P) = artinGaloisDef_216 k (algebraMap K L x) P := by
  set P' := artinGaloisDef_1256 φ s hφ P
  have hd : matrixLinearDef_196 k (algebraMap K L x) ≠ 0 := fun e => by
    simpa [e] using artin_galois_eq_lem_9070 hsep
  have hu : P.nat_deg_exists_lem (φ P'.u) = 1 := P'.artin_galois_ne_zero_lem_570.2.1
  rw [artin_galois_eq_lem_7492 hsep, artin_galois_eq_lem_7492 hsep, artin_galois_eq_lem_9840, ← artin_galois_eq_lem_7746 hsep φ s hφ, CoreArithmeticNs226.nat_deg_exists_lem, CoreArithmeticNs226.nat_deg_exists_lem,
    (schemes_curves_ne_zero_lem_194 hd P hu).2]

theorem artin_galois_mem_lem_780 {x : K} (hx : Transcendental F x) (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) {n : ℕ} {u : L}
    (hu : u ∈ submoduleDef_316 k (algebraMap K L x) n) : φ u ∈ submoduleDef_316 k (algebraMap K L x) n := by
  have hsep := artin_galois_eq_lem_8542 k L hx
  rw [submoduleDef_316, artin_galois_iff_lem_392] at hu ⊢
  intro P
  have h := hu (artinGaloisDef_1256 φ s hφ P)
  rwa [Finsupp.smul_apply, artin_galois_ne_zero_lem_34 hsep, artin_galois_eq_lem_2888 hsep, ← artin_galois_ne_zero_lem_34 hsep,
    ← Finsupp.smul_apply] at h

variable (k L)

theorem submodule_eq_lem_214 {x : K} (hx : Transcendental F x) (n : ℕ) :
    Submodule.span k (algebraMap K L '' (submoduleDef_2 F k L x n : Set K)) = submoduleDef_316 k (algebraMap K L x) n := by
  obtain ⟨act, hact⟩ := artin_galois_eq_lem_9468 F K k L
  exact submodule_abs_mem_lem_44 hact _ fun s _ hu => artin_galois_mem_lem_780 hx (act s) s (hact s) hu

omit [IsGalois F k] [CharZero F] in
theorem artin_galois_finite_lem_14 {x : K} (hx : Transcendental F x) (n : ℕ) :
    FiniteDimensional F (submoduleDef_2 F k L x n) := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis F (submoduleDef_2 F k L x n)
  have hli : LinearIndependent F ((submoduleDef_2 F k L x n).subtype ∘ b) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hk := lin_indep_eq_lem_74 k L hli
  have : FiniteDimensional k (submoduleDef_316 k (algebraMap K L x) n) := h_step_hyp_42914 _
  let v : _ → submoduleDef_316 k (algebraMap K L x) n := fun i => ⟨algebraMap K L (b i), (b i).2⟩
  have core_arithmetic_eq_lem_15176 : LinearIndependent k v := LinearIndependent.of_comp (Submodule.subtype _) hk
  have := core_arithmetic_eq_lem_15176.finite_of_isNoetherian
  exact Module.Finite.of_basis b

theorem finrank_eq_lem_310 {x : K} (hx : Transcendental F x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus k L) :
    finrank F (submoduleDef_2 F k L x n) = (2 * n - 1) * (genus k L - 1) := by
  have h := finrank_eq_lem_324 (artin_galois_eq_lem_8542 k L hx) hn hg
  rw [← submodule_eq_lem_214 k L hx n, finrank_submodule_eq_lem_12 k L] at h
  have h2 : 1 ≤ 2 * n := by omega
  have h3 : 1 ≤ genus k L := by omega
  zify [h2, h3]
  exact h

variable {k L} in
theorem submodule_eq_lem_48 {x : K} (hx : Transcendental F x) {n : ℕ} {ι : Type} {e : ι → K}
    (he : Submodule.span F (Set.range e) = submoduleDef_2 F k L x n) :
    Submodule.span k (Set.range fun i => algebraMap K L (e i)) = submoduleDef_316 k (algebraMap K L x) n := by
  rw [← submodule_eq_lem_214 k L hx n, ← he]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨e i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Submodule.mem_map_of_mem (f := (IsScalarTower.toAlgHom F K L).toLinearMap) hy
    rw [Submodule.map_span, ← Set.range_comp] at hy'
    exact Submodule.span_le_restrictScalars F k _ hy'

end Arithmetic2.CurveReduction
