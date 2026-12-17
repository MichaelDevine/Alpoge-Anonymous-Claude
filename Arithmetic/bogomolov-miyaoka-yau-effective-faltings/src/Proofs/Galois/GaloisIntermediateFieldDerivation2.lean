module
public import Proofs.Galois.GaloisIntermediateFieldDerivation

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open IntermediateField Module aux_sym_6463.V AuxNs4718

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsAlgClosed k] [aux_sym_6047 k L] [IsGalois F k] [CharZero F]

private def ringHomAlgHomComapDef_3 (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : aux_sym_360 k L) : aux_sym_360 k L :=
  ⟨P.1.comap (φ : L →+* L), fun g => by
      obtain ⟨f, hf⟩ := P.2.1 g
      exact ⟨φ.symm f, by simp [hf]⟩,
    fun a ha => by simpa [hφ] using P.2.2 (s a) ((map_ne_zero s).2 ha)⟩

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [aux_sym_6047 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem eq_of_alg_hom_lem_280 (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : aux_sym_360 k L) (f : L) :
    (ringHomAlgHomComapDef_3 φ s hφ P).aux_sym_61 f = P.aux_sym_61 (φ f) := rfl

omit [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem aux_eq_lem_11901 {x : L} (hx : auxDef_12956 k x) (P : aux_sym_360 k L) :
    auxDef_1521 k x P = -P.aux_sym_61 (aux_sym_1376 k x P.u) := by
  have h := aux_eq_lem_9095 hx (aux_lem_28459 P) x
  rw [aux_eq_lem_14274 hx] at h
  have ha : aux_sym_1376 k x P.u ≠ 0 := left_ne_zero_of_mul_eq_one h.symm
  have hb : aux_sym_1376 k P.u x ≠ 0 := right_ne_zero_of_mul_eq_one h.symm
  have e := congrArg P.aux_sym_61 h
  rw [P.aux_lem_136 ha hb, ← map_one (algebraMap k L), P.alg_hom_eq_zero_lem_20] at e
  rw [auxDef_1521]
  linarith

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem alg_hom_eq_lem_298 {x : K} (hsep : auxDef_12956 k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (f : L) :
    aux_sym_1376 k (algebraMap K L x) (φ f) = φ (aux_sym_1376 k (algebraMap K L x) f) := by
  set d := aux_sym_1376 k (algebraMap K L x)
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
    simp [D', D, d, AlgEquiv.commutes, aux_eq_lem_14274 hsep]
  have e := congrArg (fun δ : Derivation k L L => δ f) (eq_of_derivation_lem_793 hsep D')
  simp only [h1, one_smul] at e
  exact (AlgEquiv.symm_apply_eq φ).mp e

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem alg_hom_eq_lem_111 {x : K} (hsep : auxDef_12956 k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : aux_sym_360 k L) :
    auxDef_1521 k (algebraMap K L x) (ringHomAlgHomComapDef_3 φ s hφ P) = auxDef_1521 k (algebraMap K L x) P := by
  set P' := ringHomAlgHomComapDef_3 φ s hφ P
  have hd : aux_sym_1376 k (algebraMap K L x) ≠ 0 := fun e => by
    simpa [e] using aux_eq_lem_14274 hsep
  have hu : P.aux_sym_61 (φ P'.u) = 1 := P'.exp_ne_zero_lem_2.2.1
  rw [aux_eq_lem_11901 hsep, aux_eq_lem_11901 hsep, eq_of_alg_hom_lem_280, ← alg_hom_eq_lem_298 hsep φ s hφ, aux_sym_360.aux_sym_61, aux_sym_360.aux_sym_61,
    (ne_zero_of_derivation_lem_38 hd P hu).2]

theorem alg_hom_mem_lem_38 {x : K} (hx : Transcendental F x) (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) {n : ℕ} {u : L}
    (hu : u ∈ submoduleDef_147 k (algebraMap K L x) n) : φ u ∈ submoduleDef_147 k (algebraMap K L x) n := by
  have hsep := alg_hom_lem_174 k L hx
  rw [submoduleDef_147, exp_iff_lem_10] at hu ⊢
  intro P
  have h := hu (ringHomAlgHomComapDef_3 φ s hφ P)
  rwa [Finsupp.smul_apply, aux_eq_lem_946 hsep, alg_hom_eq_lem_111 hsep, ← aux_eq_lem_946 hsep,
    ← Finsupp.smul_apply] at h

variable (k L)

theorem submodule_eq_lem_29 {x : K} (hx : Transcendental F x) (n : ℕ) :
    Submodule.span k (algebraMap K L '' (aux_decl_58 F k L x n : Set K)) = submoduleDef_147 k (algebraMap K L x) n := by
  obtain ⟨act, hact⟩ := alg_hom_eq_lem_375 F K k L
  exact submodule_alg_hom_eq_lem_3 hact _ fun s _ hu => alg_hom_mem_lem_38 hx (act s) s (hact s) hu

omit [IsGalois F k] [CharZero F] in
theorem aux_lem_4437 {x : K} (hx : Transcendental F x) (n : ℕ) :
    FiniteDimensional F (aux_decl_58 F k L x n) := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis F (aux_decl_58 F k L x n)
  have hli : LinearIndependent F ((aux_decl_58 F k L x n).subtype ∘ b) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hk := lin_indep_alg_hom_lem_2 k L hli
  have : FiniteDimensional k (submoduleDef_147 k (algebraMap K L x) n) := h_step_37904 _
  let v : _ → submoduleDef_147 k (algebraMap K L x) n := fun i => ⟨algebraMap K L (b i), (b i).2⟩
  have aux_sym_6589 : LinearIndependent k v := LinearIndependent.of_comp (Submodule.subtype _) hk
  have := aux_sym_6589.finite_of_isNoetherian
  exact Module.Finite.of_basis b

theorem finrank_eq_lem_76 {x : K} (hx : Transcendental F x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ aux_sym_2928 k L) :
    finrank F (aux_decl_58 F k L x n) = (2 * n - 1) * (aux_sym_2928 k L - 1) := by
  have h := finrank_eq_lem_81 (alg_hom_lem_174 k L hx) hn hg
  rw [← submodule_eq_lem_29 k L hx n, finrank_submodule_eq_lem_5 k L] at h
  have h2 : 1 ≤ 2 * n := by omega
  have h3 : 1 ≤ aux_sym_2928 k L := by omega
  zify [h2, h3]
  exact h

variable {k L} in
theorem submodule_alg_hom_eq_lem_2 {x : K} (hx : Transcendental F x) {n : ℕ} {ι : Type} {e : ι → K}
    (he : Submodule.span F (Set.range e) = aux_decl_58 F k L x n) :
    Submodule.span k (Set.range fun i => algebraMap K L (e i)) = submoduleDef_147 k (algebraMap K L x) n := by
  rw [← submodule_eq_lem_29 k L hx n, ← he]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨e i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Submodule.mem_map_of_mem (f := (IsScalarTower.toAlgHom F K L).toLinearMap) hy
    rw [Submodule.map_span, ← Set.range_comp] at hy'
    exact Submodule.span_le_restrictScalars F k _ hy'

end aux_sym_5167.aux_sym_3096
