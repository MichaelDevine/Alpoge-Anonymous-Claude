import Proofs.NumberField.NumberFieldMatrixComplexIff
import Proofs.Matrix.MatrixSubmoduleLinearMap93
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 aux_sym_9370 eq_of_matrix_lem_400 eq_of_matrix_lem_234 aux_eq_lem_13394 aux_decl_596 aux_sym_10238 submoduleDef_139 aux_sym_4484 auxDef_10761 aux_sym_2504 aux_sym_3102 aux_sym_6506 aux_lem_29001)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

structure aux_sym_9729 (N : ℕ) (ε : AuxNs196 g ℚ) (𝔨 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (T : aux_sym_3628 (g + r)) : Prop where
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  aux_sym_9805 : AuxNs2322 𝔨 B (submoduleDef_139 B)
  s1 : AuxNs4273 𝔨.toSubmodule N
  s2 : AuxNs4273 B N
  aux_sym_5336 : ∀ a ∈ 𝔨, ε * a = a
  aux_sym_5555 : ∀ b ∈ B, ε * b = b
  aux_sym_7353 : aux_sym_3549 ℝ ε * aux_sym_822 (aux_sym_358 T) ∈ aux_sym_4713 𝔨
  aux_sym_6589 : aux_sym_3549 ℝ ε * aux_sym_4028 T ∈ aux_sym_9204 ℝ B
  aux_sym_7068 : auxDef_10761 ⊥ (mk false 𝔨 B (submoduleDef_139 B)) T

theorem eq_of_matrix_submodule_lem_9 {m n : Type} [Fintype m] {U : Submodule ℚ (Matrix m n ℚ)} {ε : Matrix m m ℚ} (h : ∀ b ∈ U, ε * b = b) :
    ∀ Y ∈ aux_sym_9204 ℝ U, aux_sym_3549 ℝ ε * Y = Y := fun _ y => LinearMap.eqOn_span (f := aux_sym_3102 (aux_sym_3549 ℝ ε)) (g := LinearMap.id) (by
  rintro _ ⟨b, hb, rfl⟩; exact (aux_sym_9370 ε b).symm.trans (congrArg (aux_sym_3549 ℝ) (h b hb))) y
theorem aux_sym_4281 (E : Ext) (F : aux_sym_2504) {N : ℕ} {T : aux_sym_3628 (g + r)} (m : T ∈ aux_sym_10858 g r) (h : aux_sym_7288.AuxNs200 N T) :
    ∃ β ε 𝔨 B, aux_decl_405 β ∧ aux_sym_10647 (2 * N * N) β ∧ aux_sym_10453 (N ^ 2) ε ∧ ε * ε = ε ∧ ε ≠ 0 ∧ aux_sym_9729 N ε 𝔨 B (complexDef_601 β T) := by
  obtain ⟨e, 𝔨, B, v₀, aux_sym_3759, e1, e2, be, -, sk, s1, s2, aux_sym_5336, aux_sym_5555, aux_sym_7353, aux_sym_6589, aux_sym_3055, aux_sym_2416⟩ := h
  have aux_sym_9805 : AuxNs2322 𝔨 B (submoduleDef_139 B) := ⟨sk, fun S hS => aux_sym_7288.G.aux_lem_11128 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (aux_sym_5336 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, aux_sym_2105, aux_sym_8380⟩ := F.aux_sym_6713 ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_8380 T m
  have aux_sym_10678 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have un : ∀ {κ : Type} (b : Matrix (aux_sym_6975 g) κ ℚ), aux_sym_345 e * b = N • b → ((N : ℚ)⁻¹ • aux_sym_345 e) * b = b := fun b k => by
    rw [Matrix.smul_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ aux_sym_10678]
  have aux_sym_2758 : ((N : ℚ)⁻¹ • aux_sym_345 e) * ((N : ℚ)⁻¹ • aux_sym_345 e) = (N : ℚ)⁻¹ • aux_sym_345 e := by
    rw [Matrix.mul_smul, un (aux_sym_345 e) (by rw [← aux_sym_918.aux_sym_2869, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e)]
  have ad : ((N : ℚ)⁻¹ • aux_sym_345 e)ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ((N : ℚ)⁻¹ • aux_sym_345 e) := by
    have := congrArg aux_sym_345 e2
    rw [aux_sym_918.aux_sym_2869, aux_sym_918.aux_sym_2869, show aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ from map_J (Fin g) (Int.castRingHom ℚ)] at this
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this
  have aux_sym_10448 : aux_sym_10453 (N ^ 2) ((N : ℚ)⁻¹ • aux_sym_345 e) := ⟨N, e, aux_sym_3759, Nat.le_self_pow two_ne_zero N,
    aux_sym_7288.G.aux_iff_lem_1129.1 (by exact_mod_cast be), (smul_inv_smul₀ aux_sym_10678 _).symm⟩
  have aux_sym_7167 : aux_sym_3549 ℝ ((N : ℚ)⁻¹ • aux_sym_345 e) * aux_sym_822 (aux_sym_358 T) ∈ aux_sym_4713 𝔨 := by
    rw [eq_of_matrix_lem_400, smul_mul_assoc]; exact Submodule.smul_mem _ _ aux_sym_7353
  have v1 : aux_sym_3549 ℝ ((N : ℚ)⁻¹ • aux_sym_345 e) * aux_sym_4028 T - aux_sym_4062 ((N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ)) ∈ aux_sym_9204 ℝ B := by
    convert Submodule.smul_mem _ (((N : ℚ)⁻¹ : ℚ) : ℝ) aux_sym_6589 using 1
    rw [eq_of_matrix_lem_400, smul_sub, Matrix.smul_mul]
    congr 1
    ext; simp [aux_sym_4062]
  have aux_sym_8407 := fun a ha => un a (aux_sym_5336 a ha).1
  have aux_sym_6691 := fun a ha => un a (aux_sym_5555 a ha).1
  generalize (N : ℚ)⁻¹ • aux_sym_345 e = ε at aux_sym_2758 ad aux_sym_10448 aux_sym_7167 v1 aux_sym_8407 aux_sym_6691
  have u1 : ∀ Y ∈ aux_sym_4713 𝔨, aux_sym_3549 ℝ ε * Y = Y := eq_of_matrix_submodule_lem_9 (U := 𝔨.toSubmodule) aux_sym_8407
  have aux_sym_8753 : ∀ b ∈ aux_sym_9204 ℝ B, aux_sym_3549 ℝ ε * b = b := eq_of_matrix_submodule_lem_9 aux_sym_6691
  have v2 : aux_sym_3549 ℝ ε * aux_sym_4028 (complexDef_601 (aux_sym_175 1 ((N : ℚ)⁻¹ • v₀.map Int.cast) 0)⁻¹ T) ∈ aux_sym_9204 ℝ B := by
    rwa [← aux_sym_8753 _ v1, Matrix.mul_sub, ← Matrix.mul_assoc, ← aux_sym_9370, aux_sym_2758, ← Matrix.mul_sub, ← aux_sym_8421] at v1
  refine ⟨_, ε, 𝔨, B, (F.aux_sym_4723 g r _ p).1, (aux_lem_14029 (matrix_lem_117 aux_sym_3759) (by simpa using (aux_sym_10647.int v₀).aux_decl_448 aux_sym_3759) (matrix_lem_123 aux_sym_3759)).aux_decl_130 p.1,
    aux_sym_10448, aux_sym_2758, fun z => ?_, ad, aux_sym_9805, s1, s2, aux_sym_8407, aux_sym_6691, aux_sym_9222.symm ▸ aux_sym_7167, v2, F.aux_sym_7068 E.fr.aux_sym_2854 E.aux_sym_2765.2.2.2.2.2.2 t1
      (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) aux_sym_9805 (ε := aux_sym_3549 ℝ ε) (by
        have := congrArg (aux_sym_3549 ℝ) ad
        rwa [aux_sym_9370, aux_sym_9370, aux_eq_lem_13394] at this) u1 aux_sym_8753 (fun b hb => ?_) (aux_sym_9222.symm ▸ aux_sym_7167) v2 (aux_sym_9222 ▸ aux_sym_3055) (aux_sym_9222 ▸ aux_sym_2416)⟩
  · obtain ⟨τ', x, y⟩ := aux_sym_2416
    have := u1 _ x.2
    rw [z, aux_sym_7288.G.matrix_eq_zero_lem_22, zero_mul] at this
    exact y ((F.l1 g).2.1 x.1 m.2 (sub_eq_zero.1 this.symm))
  · rw [(F.aux_sym_4723 g r _ p).2.2.1 _ _ t1, t2, aux_sym_2105 _ _ _ aux_sym_7288.G.aux_lem_26010]
    have := add_mem (aux_sym_5555 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : aux_sym_2832.aux_decl_215 g _ ≤ aux_sym_2974 (submoduleDef_146 r) T)
      (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
        ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
    rw [F.aux_eq_lem_4391] at this
    generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
    simpa [show aux_sym_6869 b₀ 0 = 0 by simp [aux_sym_6869]] using this

theorem aux_lem_7145 {m n m' n' : Type} (φ : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ) {U : Submodule ℚ (Matrix m n ℚ)}
    {V : Submodule ℚ (Matrix m' n' ℚ)} {N K : ℕ} (h : AuxNs4273 U N) (e : ∀ x, x ∈ V ↔ ∃ a ∈ U, φ a = x) {t : ℚ} (t0 : t ≠ 0)
    (b : ∀ a, aux_sym_4484 N a → aux_sym_4484 K (t • φ a)) : AuxNs4273 V K := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := (e x).1 hx
  refine aux_lem_20155 φ (fun y z => (Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span ?_)) (h ha)
  exact ⟨V.smul_mem t ((e _).2 ⟨y, z.1, rfl⟩), b y z.2⟩
theorem aux_eq_lem_13126 {R : Type} [CommRing R] {ε Y : AuxNs196 g R} (e : εᵀ * J (Fin g) R = J (Fin g) R * ε) (a : aux_sym_2941 Y)
    (b : aux_sym_2941 (ε * Y)) : Y * ε = ε * Y := by
  unfold aux_sym_2941 at a b
  rw [transpose_mul] at b
  linear_combination (norm := noncomm_ring) J_squared (Fin g) R * (Y * ε - ε * Y) - J (Fin g) R * a * ε
    + J (Fin g) R * b - J (Fin g) R * Yᵀ * e

theorem aux_sym_7495 (E : Ext) (F : aux_sym_2504) (hD : aux_sym_6401) {N P D : ℕ} {ε α : AuxNs196 (g₀ + g₁) ℚ} {𝔨 B} {T : aux_sym_3628 ((g₀ + g₁) + r)}
    (C : aux_sym_9729 N ε 𝔨 B T) (s : α ∈ symplecticGroup (Fin (g₀ + g₁)) ℚ) (e : α * ε = up (Fin.natAdd g₀) 1 * α) (aux_sym_1531 : 0 < D)
    (hα : aux_sym_4484 (P ^ 1) ((D : ℚ) • α)) (aux_sym_3199 : 2 ≤ P) (hn : Fintype.card (aux_sym_6975 (g₀ + g₁)) ≤ P) (hN : N ≤ P ^ 1) :
    ∃ T₀ ∈ aux_sym_10858 g₀ r, ∃ T₁ ∈ aux_sym_10858 g₁ r, ∃ h_step_7430 B₁, complexDef_601 (aux_sym_175 α 0 0) T = aux_sym_4711 T₀ T₁ ∧ submoduleDef_97 (P ^ 9) h_step_7430 B₁ (submoduleDef_139 B) ∧
      aux_sym_9078.aux_sym_7570 h_step_7430 (aux_sym_358 T₁) ∧ aux_sym_4028 T₁ ∈ aux_sym_9204 ℝ B₁ ∧ AuxNs2423 h_step_7430 B₁ (submoduleDef_139 B) (aux_sym_4711 T₀ T₁) := by
  have hh := Fin.natAdd_injective g₁ g₀
  have m := C.aux_sym_7068.1.1
  have d := SymplecticGroup.symplectic_det s
  have u : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := Nat.pow_le_pow_right (by omega)
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1531.ne'
  have ii : aux_sym_4484 (P ^ 0) (aux_decl_62 ℚ (@Fin.natAdd g₁ g₀)) := ⟨aux_decl_62 ℤ _, fun x y => by
    simp only [aux_decl_62, submatrix_apply, one_apply]; split_ifs <;> simp, eq_of_ring_hom_lem_86 (Int.castRingHom ℚ) _⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Matrix (aux_sym_6975 g₁) (aux_sym_6975 (g₀ + g₁)) ℚ, (aux_decl_62 ℚ (@Fin.natAdd g₁ g₀))ᵀ * α = ψ := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (aux_sym_6975 (g₀ + g₁)) (aux_sym_6975 g₁) ℚ, α⁻¹ * aux_decl_62 ℚ (@Fin.natAdd g₁ g₀) = ψ' := ⟨_, rfl⟩
  have aux_sym_7635 : aux_sym_4484 (P ^ 2) ((D : ℚ) • ψ) := by rw [← hψ, ← Matrix.mul_smul]; exact ii.aux_sym_79.mul hn hα
  have aux_sym_4725 : aux_sym_4484 (P ^ 4) ((D : ℚ) • ψ') := by
    have := ((aux_lem_29001.aux_sym_191.mul hn hα.aux_sym_79).mul hn aux_lem_29001).mul hn ii
    rwa [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← SymplecticGroup.inv_eq_symplectic_inv _ s,
      hψ'] at this
  have aux_sym_838 : aux_decl_62 ℚ (@Fin.natAdd g₁ g₀) * ψ = α * ε := by rw [e, ← hψ, up, Matrix.mul_one, Matrix.mul_assoc]
  have p1 : ψ' * ψ = ε := by rw [← hψ', Matrix.mul_assoc, aux_sym_838, nonsing_inv_mul_cancel_left _ _ d]
  have p2 : ψ * ε = ψ := by
    nth_rewrite 1 [← hψ]
    rw [Matrix.mul_assoc, ← aux_sym_838, ← Matrix.mul_assoc, aux_eq_lem_5963 hh, Matrix.one_mul]
  have aux_sym_2364 : ψ' * (aux_decl_62 ℚ (@Fin.natAdd g₁ g₀))ᵀ = ε * α⁻¹ := by
    rw [← p1, ← hψ, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ d, Matrix.mul_one]
  have aux_sym_7726 : ψᵀ * J (Fin g₁) ℚ = J (Fin (g₀ + g₁)) ℚ * ψ' := by
    rw [← hψ, ← hψ', transpose_mul, transpose_transpose, Matrix.mul_assoc, ← aux_eq_lem_4331, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    nth_rewrite 2 [← SymplecticGroup.mem_iff'.1 s]
    rw [mul_nonsing_inv_cancel_right _ _ d]
  have aux_sym_8279 : J (Fin g₁) ℚ * ψ = ψ'ᵀ * J (Fin (g₀ + g₁)) ℚ := by simpa [J_transpose] using congrArg transpose aux_sym_7726
  have aux_sym_9236 : ∀ a ∈ 𝔨, a * ε = a := fun a h =>
    (aux_eq_lem_13126 C.adj (C.aux_sym_9805.1 a h) ((C.aux_sym_5336 a h).symm ▸ C.aux_sym_9805.1 a h)).trans (C.aux_sym_5336 a h)
  have mm : ∀ {κ : Type} (a : AuxNs196 (g₀ + g₁) ℚ) (x : Matrix (aux_sym_6975 (g₀ + g₁)) κ ℚ), ε * x = x →
      ψ * a * ψ' * (ψ * x) = ψ * (a * x) := fun a x h => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1, h, Matrix.mul_assoc]
  obtain ⟨h_step_7430, h_step_40631⟩ : ∃ h_step_7430 : Lie g₁, ∀ x, x ∈ h_step_7430 ↔ ∃ a ∈ 𝔨, ψ * a * ψ' = x :=
    ⟨aux_decl_596 _ ⟨0, zero_mem _, by simp⟩
      (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, by rw [Matrix.mul_add, Matrix.add_mul]⟩)
      (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔨.smul_mem c x, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩)
      (by
        rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
        refine ⟨_, aux_sym_10238 x y, ?_⟩
        rw [← Matrix.mul_assoc _ (ψ * b), ← Matrix.mul_assoc _ (ψ * a), mm a b (C.aux_sym_5336 b y), mm b a (C.aux_sym_5336 a x),
          Matrix.mul_sub, Matrix.sub_mul]), fun _ => Iff.rfl⟩
  have aux_sym_1749 : ∀ b ∈ B, ∀ b' : aux_sym_2832.aux_sym_8656 (g₀ + g₁) r ℚ, (ψ * b')ᵀ * J (Fin g₁) ℚ * (ψ * b) = b'ᵀ * J (Fin (g₀ + g₁)) ℚ * b :=
    fun b h b' => by
    rw [transpose_mul, Matrix.mul_assoc b'ᵀ, aux_sym_7726, ← Matrix.mul_assoc b'ᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1,
      C.aux_sym_5555 b h]
  have aux_sym_9805 : AuxNs2322 h_step_7430 (B.map (aux_sym_3102 ψ)) (submoduleDef_139 B) := ⟨fun x h => by
      obtain ⟨a, y, rfl⟩ := (h_step_40631 x).1 h
      have := congrArg (ψ'ᵀ * · * ψ') (C.aux_sym_9805.1 a y)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
      rw [aux_sym_2941, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_7726, ← Matrix.mul_assoc (J _ ℚ),
        ← Matrix.mul_assoc (J _ ℚ), aux_sym_8279]
      simpa only [Matrix.mul_assoc] using this, C.aux_sym_9805.2.1, fun x h _ ⟨b, y, z⟩ => by
      obtain ⟨a, w, rfl⟩ := (h_step_40631 x).1 h
      exact ⟨_, C.aux_sym_9805.2.2.1 a w b y, z ▸ (mm a b (C.aux_sym_5555 b y)).symm⟩, by
      rintro _ ⟨b, x, rfl⟩ _ ⟨b', y, rfl⟩
      exact Submodule.subset_span ⟨b, x, b', y, congrArg₂ _ (aux_sym_1749 b x b') (aux_sym_1749 b' y b)⟩⟩
  obtain ⟨a1, a2, a3, -⟩ := aux_eq_lem_13894 E s (0 : aux_sym_2832.aux_sym_8656 _ r ℚ) isSymm_zero m
  have aux_sym_1850 : aux_sym_3549 ℝ α⁻¹ * aux_sym_3549 ℝ α = 1 := by rw [← aux_sym_9370, nonsing_inv_mul _ d, aux_sym_7288.G.matrix_eq_lem_314]
  have h_step_38890 : aux_sym_822 (aux_sym_358 (complexDef_601 (aux_sym_175 α 0 0) T)) = aux_sym_3549 ℝ α * aux_sym_822 (aux_sym_358 T) * aux_sym_3549 ℝ α⁻¹ := by
    rw [a2, (((F.aux_sym_1247 _).2.2.2 α s).2 (aux_sym_358 T) m.2).2.1, ← inv_eq_left_inv aux_sym_1850]; rfl
  have ir : aux_sym_3549 ℝ (aux_decl_62 ℚ (@Fin.natAdd g₁ g₀)) = aux_decl_62 ℝ (@Fin.natAdd g₁ g₀) := eq_of_ring_hom_lem_86 (Rat.castHom ℝ) _
  have aux_sym_1323 : (aux_decl_62 ℝ (@Fin.natAdd g₁ g₀))ᵀ * aux_sym_3549 ℝ α = aux_sym_3549 ℝ ψ * aux_sym_3549 ℝ ε := by rw [← aux_sym_9370, p2, ← hψ, aux_sym_9370, ← ir]; rfl
  obtain ⟨T₀, m₀, T₁, m₁, eT⟩ := (hD g₀ g₁ r).2 _ a1 (by
    have x : up (Fin.natAdd g₀) (1 : AuxNs196 g₁ ℝ) = aux_sym_3549 ℝ α * aux_sym_3549 ℝ ε * aux_sym_3549 ℝ α⁻¹ := by
      rw [← aux_sym_9370, ← aux_sym_9370, e, mul_nonsing_inv_cancel_right _ _ d]
      exact ((aux_eq_lem_6579 (Rat.castHom ℝ) 1).trans (congrArg _ aux_sym_7288.G.matrix_eq_lem_314)).symm
    have y := aux_eq_lem_13126 (ε := aux_sym_3549 ℝ ε) (by
      have := congrArg (aux_sym_3549 ℝ) C.adj
      rwa [aux_sym_9370, aux_sym_9370, aux_eq_lem_13394] at this) ((F.l1 _).1 (aux_sym_358 T) m.2).2.1 (aux_sym_6091.G.aux_lem_9645 E.fr.aux_sym_2854 C.aux_sym_9805.1 C.aux_sym_7353)
    rw [h_step_38890, x]
    linear_combination (norm := noncomm_ring) aux_sym_3549 ℝ α * aux_sym_822 (aux_sym_358 T) * aux_sym_1850 * aux_sym_3549 ℝ ε * aux_sym_3549 ℝ α⁻¹ + aux_sym_3549 ℝ α * y * aux_sym_3549 ℝ α⁻¹
      - aux_sym_3549 ℝ α * aux_sym_3549 ℝ ε * aux_sym_1850 * aux_sym_822 (aux_sym_358 T) * aux_sym_3549 ℝ α⁻¹)
  obtain ⟨-, c1, c2, -⟩ := (hD g₀ g₁ r).1 _ m₀ _ m₁
  replace c2 : aux_sym_4028 (aux_sym_4711 T₀ T₁) = aux_decl_62 ℝ (@Fin.castAdd g₀ g₁) * aux_sym_4028 T₀ + aux_decl_62 ℝ (@Fin.natAdd g₁ g₀) * aux_sym_4028 T₁ := c2
  have aux_sym_8253 := aux_eq_zero_lem_962 (R := ℝ) fun (x : Fin g₁) (y : Fin g₀) => (aux_lem_4997 y x).symm
  refine ⟨T₀, m₀, T₁, m₁, h_step_7430, _, eT, ⟨aux_sym_9805, aux_lem_7145 (aux_sym_6506 ψ' ∘ₗ aux_sym_3102 ψ) C.s1 h_step_40631 (mul_ne_zero D1 D1) fun a h => ?_,
    aux_lem_7145 (aux_sym_3102 ψ) C.s2 (fun _ => Iff.rfl) D1 fun a h => ?_, fun S h => aux_lem_20155 .id ?_ h⟩, ⟨m₁.2, aux_sym_9805.1, ?_⟩, ?_,
    fun X x => ⟨x.1, ?_⟩⟩
  · have := (aux_sym_7635.mul hn (h.up hN)).mul hn aux_sym_4725
    rwa [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
  · have := (aux_sym_7635.mul hn (h.up hN)).up (u (show _ ≤ 9 by omega))
    rwa [Matrix.smul_mul] at this
  · rintro _ ⟨b, x, b', y, rfl⟩
    change (matrixLinearMapDef_5 ℚ).flip b' b ∈ _
    refine aux_lem_20155 _ (fun b z => ?_) (C.s2 x)
    change matrixLinearMapDef_5 ℚ b b' ∈ _
    refine aux_lem_20155 _ (fun b' z' => Submodule.subset_span ?_) (C.s2 y)
    exact ⟨Submodule.subset_span ⟨b, z.1, b', z'.1, rfl⟩, ((aux_sym_4484.up z.2 hN).aux_sym_6869 aux_sym_3199 hn (aux_sym_4484.up z'.2 hN)).up (u (by omega))⟩
  · have := congrArg ((aux_decl_62 ℝ (@Fin.natAdd g₁ g₀))ᵀ * · * aux_decl_62 ℝ (@Fin.natAdd g₁ g₀)) (c1.symm.trans (eT ▸ h_step_38890))
    beta_reduce at this
    rw [Matrix.mul_add, Matrix.add_mul, aux_lem_30899 hh, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_8253, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_1323, Matrix.mul_assoc, ← ir,
      ← aux_sym_9370 α⁻¹, hψ', Matrix.mul_assoc (aux_sym_3549 ℝ ψ) (aux_sym_3549 ℝ ε)] at this
    rw [this]
    exact mem_of_matrix_submodule_lem_21 (U := 𝔨.toSubmodule) (aux_sym_6506 (aux_sym_3549 ℝ ψ') ∘ₗ aux_sym_3102 (aux_sym_3549 ℝ ψ)) (aux_sym_9204 ℝ h_step_7430.toSubmodule) (fun a h => by
      have := aux_sym_8489 (K := ℝ) (U := h_step_7430.toSubmodule) ((h_step_40631 _).2 ⟨a, h, rfl⟩)
      rwa [aux_sym_9370, aux_sym_9370] at this) _ C.aux_sym_7353
  · have := congrArg ((aux_decl_62 ℝ (@Fin.natAdd g₁ g₀))ᵀ * ·) (c2.symm.trans (eT ▸ a3))
    beta_reduce at this
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_8253, aux_eq_lem_5963 hh, Matrix.zero_mul, zero_add, Matrix.one_mul,
      show aux_sym_4062 (0 : aux_sym_2832.aux_sym_8656 _ r ℚ) = 0 from aux_sym_7288.G.matrix_eq_zero_lem_22, add_zero, ← Matrix.mul_assoc, show toR α = aux_sym_3549 ℝ α from rfl, aux_sym_1323,
      Matrix.mul_assoc] at this
    rw [this]
    exact mem_of_matrix_submodule_lem_21 (aux_sym_3102 (aux_sym_3549 ℝ ψ)) _ (fun a h => by
      have := aux_sym_8489 (K := ℝ) (U := B.map (aux_sym_3102 ψ)) (A := ψ * a) ⟨a, h, rfl⟩
      rwa [aux_sym_9370] at this) _ C.aux_sym_6589
  · have p := aux_lem_23128 E s (0 : aux_sym_2832.aux_sym_8656 _ r ℚ) isSymm_zero
    obtain ⟨𝔫, c⟩ := aux_sym_7288.G.exists_of_det_lem (SymplecticGroup.symplectic_det p.1) (mk false 𝔨 B (submoduleDef_139 B))
    have i := (F.aux_lem_31109 p c C.aux_sym_7068).2.1
    rw [eT] at i
    refine aux_lem_27600 (sup_le le_rfl fun A h => ?_) (i ⟨x.1, aux_lem_27600 (fun A h => ?_) x.2⟩).2
    · obtain ⟨S, y, rfl⟩ := (aux_iff_lem_1976 E).1 h
      rw [(Submodule.mem_bot ℚ).1 y, aux_eq_zero_lem_727 E.aux_sym_2765.1]
      exact zero_mem _
    · obtain ⟨_, y, rfl⟩ := (aux_iff_lem_1423 (aux_injective_lem_212 hh)).1 h
      obtain ⟨_, aux_sym_2778, _, ⟨v, y2, rfl⟩, S, h_step_28263, rfl⟩ := (aux_iff_lem_156 E aux_sym_9805).1 y
      obtain ⟨a, aux_sym_9215, rfl⟩ := (h_step_40631 _).1 aux_sym_2778
      have := (c _).1 ((aux_iff_lem_156 E C.aux_sym_9805).2 ⟨a, aux_sym_9215, v, y2, S, h_step_28263, rfl⟩)
      rw [aux_lem_19807 E s 0 isSymm_zero 0 (C.aux_sym_9805.1 a aux_sym_9215)] at this
      change up _ (aux_sym_241 0 _ (ψ * v) S) ∈ _
      rw [aux_eq_lem_14500, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_838, Matrix.mul_assoc _ ψ', aux_sym_2364,
        Matrix.mul_assoc α ε a, C.aux_sym_5336 a aux_sym_9215, Matrix.mul_assoc α ε v, C.aux_sym_5555 v y2, ← Matrix.mul_assoc, Matrix.mul_assoc α a ε,
        aux_sym_9236 a aux_sym_9215]
      simpa [aux_sym_6869] using this

theorem aux_lem_33116 (aux_sym_5558 : auxDef_2417) (aux_sym_629 : auxDef_5463) : auxDef_8352 := by
  intro E hS _ hD _ g r
  have F : aux_sym_2504 := ⟨E.fr.aux_sym_9303, E.fr.hL2, E.aux_sym_2765.1, E.aux_sym_2765.2.1, E.aux_sym_2765.2.2.1, E.aux_sym_2765.2.2.2.1, E.aux_sym_2765.2.2.2.2.1, E.aux_sym_2765.2.2.2.2.2.1, aux_sym_5558, aux_sym_629⟩
  obtain ⟨cS, hS⟩ := hS g
  have aux_sym_5409 := (((aux_sym_7730.const (Fintype.card (aux_sym_6975 g))).add aux_sym_7730.aux_sym_105).add (((aux_sym_7730.aux_decl_6.pow 2).add aux_sym_7730.aux_sym_105).pow cS)).add aux_sym_7730.aux_decl_6
  obtain ⟨c, hc⟩ := (aux_sym_5409.pow 9).add (((aux_sym_7730.aux_sym_105.mul aux_sym_5409).mul aux_sym_5409).mul ((aux_sym_7730.aux_sym_105.mul aux_sym_7730.aux_decl_6).mul aux_sym_7730.aux_decl_6))
  refine ⟨c, fun X T m ⟨γ, N, hγ, hN, aux_sym_1771⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, h_step_27517, aux_sym_10448, aux_sym_2758, e0, C⟩ := aux_sym_4281 E F (F.aux_sym_3423 m hγ).1 aux_sym_1771
  obtain ⟨k, aux_sym_9338, α, s, ⟨D, A, aux_sym_1531, aux_sym_10601, aux_sym_5053, eA⟩, e⟩ := hS _ ε aux_sym_10448 aux_sym_2758 C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le aux_sym_9338
  have dg : (diagonal fun i : aux_sym_6975 (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← aux_eq_lem_5795 k g₁, mul_add, aux_eq_lem_14785 (aux_eq_lem_15092 _ _), aux_eq_lem_14785 (aux_eq_lem_15092 _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans aux_lem_32589) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (aux_sym_6975 (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, h_step_7430, B₁, eT, t, r1⟩ := aux_sym_7495 E F hD (P := P) C s e aux_sym_1531
    (aux_sym_4484.up (show aux_sym_4484 ((N ^ 2 + 2) ^ cS) _ from ⟨A, aux_sym_5053, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := aux_lem_23128 E s (0 : aux_sym_2832.aux_sym_8656 _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, aux_sym_175 α 0 0 * β * aux_sym_345 γ.1,
    _, T₀, m₀, T₁, m₁, h_step_7430, B₁, _, aux_lem_17282 (aux_lem_17282 p pβ) (F.aux_sym_9366 hγ),
    ((aux_lem_14029 ⟨aux_sym_1531, A, eA⟩ (matrix_lem_123 aux_sym_1531) (matrix_lem_123 aux_sym_1531)).mul h_step_27517).mul (aux_sym_10647.int γ.1), ?_, ?_, of_submodule_lem_4 t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : AuxNs196 0 ℚ) 0, aux_lem_32589, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have aux_sym_3759 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have aux_sym_5737 := aux_sym_3759.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change complexDef_601 _ T = _
    rw [((F.aux_sym_3185 _ r T m).2.2.2 _ (F.aux_sym_9366 hγ)).2.2 _ (aux_lem_17282 p pβ), ← F.aux_sym_4863,
      ((F.aux_sym_3185 _ r _ (F.aux_sym_3423 m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end aux_sym_2832.aux_sym_6662
