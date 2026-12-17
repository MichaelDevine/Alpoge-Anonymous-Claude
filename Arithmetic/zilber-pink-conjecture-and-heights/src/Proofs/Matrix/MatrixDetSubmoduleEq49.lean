import Proofs.Matrix.MatrixTraceSubmodule20
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [Field R]
theorem aux_eq_lem_305 (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (v' : Matrix (Fin r) (aux_sym_6975 g) R) (S c d : AuxNs4330 r R) (x y) :
    aux_sym_7739 a v v' S c d (aux_sym_7858 g r x) (aux_sym_7858 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [aux_sym_7739, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
def linearMapDef_42 (R : Type) [CommRing R] {m n m' n' : Type} (e : m' → m) (f : n' → n) : Matrix m n R →ₗ[R] Matrix m' n' R where
  toFun A := A.submatrix e f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev aux_sym_7430 (R : Type) [CommRing R] : AuxNs196 (g + r) R →ₗ[R] AuxNs196 g R := linearMapDef_42 R (fun i => aux_sym_7858 g r (.inl i)) fun i => aux_sym_7858 g r (.inl i)
abbrev aux_sym_9334 (R : Type) [CommRing R] : AuxNs196 (g + r) R →ₗ[R] aux_sym_8656 g r R :=
  linearMapDef_42 R (fun i => aux_sym_7858 g r (.inl i)) fun j => aux_sym_7858 g r (.inr (.inr j))
abbrev aux_sym_8803 (R : Type) [CommRing R] : AuxNs196 (g + r) R →ₗ[R] AuxNs4330 r R :=
  linearMapDef_42 R (fun i => aux_sym_7858 g r (.inr (.inl i))) fun j => aux_sym_7858 g r (.inr (.inr j))
variable (c c' : R) (a a' : AuxNs196 g R) (v v' : aux_sym_8656 g r R) (S S' : AuxNs4330 r R)
theorem aux_eq_lem_10056 : aux_sym_7430 R (aux_sym_241 c a v S) = a := Matrix.ext fun _ _ => aux_eq_lem_305 ..
theorem aux_eq_lem_14516 : aux_sym_9334 R (aux_sym_241 c a v S) = v := Matrix.ext fun _ _ => aux_eq_lem_305 ..
theorem aux_eq_lem_6813 : aux_sym_8803 R (aux_sym_241 c a v S) = S := Matrix.ext fun _ _ => aux_eq_lem_305 ..
theorem aux_eq_lem_1170 (j : Fin r) : aux_sym_241 c a v S (aux_sym_7858 g r (.inr (.inr j))) (aux_sym_7858 g r (.inr (.inr j))) = c :=
  (aux_eq_lem_305 ..).trans (by simp)
def matrixLinearMapDef_5 (R : Type) [Field R] : aux_sym_8656 g r R →ₗ[R] aux_sym_8656 g r R →ₗ[R] AuxNs4330 r R := LinearMap.mk₂ R aux_sym_6869
  (fun a b c => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem aux_eq_lem_16168 : aux_sym_6869 v v' = matrixLinearMapDef_5 R v v' := rfl
theorem aux_eq_lem_1383 : aux_sym_6869 v v' = -aux_sym_6869 v' v := (neg_sub _ _).symm
theorem aux_eq_zero_lem_964 : matrixLinearMapDef_5 R v v = 0 := sub_self _
theorem aux_eq_zero_lem_1303 : aux_sym_6869 v 0 = 0 := (matrixLinearMapDef_5 R v).map_zero
theorem aux_eq_zero_lem_2029 : aux_sym_6869 0 v = 0 := by rw [aux_eq_lem_1383, aux_eq_zero_lem_1303, neg_zero]
theorem aux_lem_26010 : aux_sym_2941 (0 : AuxNs196 g R) := by simp [aux_sym_2941]
variable (m1 : auxDef_11792)
include m1
theorem aux_lem_4175 : aux_sym_241 c a v S = aux_sym_241 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem aux_sym_7463 : aux_sym_241 c a v S + aux_sym_241 c' a' v' S' = aux_sym_241 (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem aux_lem_32800 : aux_sym_241 c a v S - aux_sym_241 c' a' v' S' = aux_sym_241 (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem aux_eq_zero_lem_727 : aux_sym_241 (0 : R) 0 (0 : aux_sym_8656 g r R) 0 = 0 := by
  simpa only [sub_self] using (aux_lem_32800 (0 : R) 0 0 0 (0 : aux_sym_8656 g r R) 0 0 0 m1).symm
theorem aux_sym_7385 : c' • aux_sym_241 c a v S = aux_sym_241 (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, aux_eq_zero_lem_727 m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem aux_lem_19593 : (aux_sym_6869 v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {a a'} in
theorem aux_lem_16282 (h : aux_sym_2941 a) (h' : aux_sym_2941 a') : ⁅aux_sym_241 c a v S, aux_sym_241 c' a' v' S'⁆ =
    aux_sym_241 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (aux_sym_6869 v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.2.2.2 h h'
def linearMapDef_123 (R : Type) [Field R] (m1 : auxDef_11792) : (R × AuxNs196 g R × aux_sym_8656 g r R × AuxNs4330 r R) →ₗ[R] AuxNs196 (g + r) R where
  toFun x := aux_sym_241 x.1 x.2.1 x.2.2.1 x.2.2.2
  map_add' _ _ := (aux_sym_7463 _ _ _ _ _ _ _ _ m1).symm
  map_smul' _ _ := (aux_sym_7385 _ _ _ _ _ m1).symm
end

section
variable {G : ℕ} {α β : AuxNs196 G ℚ} {𝔩 𝔪 𝔫 : Lie G}
theorem eq_of_det_lem_17 (h : IsUnit α.det) (A B : AuxNs196 G ℚ) : α * ⁅A, B⁆ * α⁻¹ = ⁅α * A * α⁻¹, α * B * α⁻¹⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h]
theorem eq_of_det_lem_62 (h : IsUnit α.det) (A : AuxNs196 G ℚ) : α * (α⁻¹ * A * α) * α⁻¹ = A := by
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ h, mul_nonsing_inv_cancel_left _ _ h]
def auxDef_9545 (α : AuxNs196 G ℚ) : AuxNs196 G ℚ →ₗ[ℚ] AuxNs196 G ℚ := LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α
theorem aux_exists_lem_379 (h : IsUnit α.det) (𝔪 : Lie G) : ∃ 𝔩, aux_sym_8668 α 𝔩 𝔪 :=
  ⟨⟨𝔪.toSubmodule.comap (auxDef_9545 α), fun {x y} hx hy => 
    Set.mem_of_eq_of_mem (s := (𝔪 : Set _)) (eq_of_det_lem_17 h x y) (𝔪.lie_mem hx hy)⟩,
    fun _ => Iff.rfl⟩
theorem aux_lem_2776 (h : IsUnit α.det) (c : aux_sym_8668 α 𝔩 𝔪) : aux_sym_8668 α⁻¹ 𝔪 𝔩 := fun A => by
  rw [c, nonsing_inv_nonsing_inv _ h, eq_of_det_lem_62 h]
theorem exists_of_det_lem_2 (h : IsUnit α.det) (𝔩 : Lie G) : ∃ 𝔪, aux_sym_8668 α 𝔩 𝔪 :=
  (aux_exists_lem_379 (isUnit_nonsing_inv_det _ h) 𝔩).imp fun _ c => nonsing_inv_nonsing_inv _ h ▸ aux_lem_2776 (isUnit_nonsing_inv_det _ h) c
theorem aux_lem_3477 (c : aux_sym_8668 α 𝔩 𝔪) (c' : aux_sym_8668 β 𝔪 𝔫) : aux_sym_8668 (β * α) 𝔩 𝔫 := fun A => by
  rw [c, c', Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
theorem aux_lem_9751 (h : IsUnit α.det) (c : aux_sym_8668 α 𝔩 𝔪) : aux_sym_8668 α 𝔩.normalizer 𝔪.normalizer := fun A => by
  simp only [LieSubalgebra.mem_normalizer_iff]
  refine ⟨fun hA B hB => ?_, fun hA B hB => ?_⟩
  · rw [← eq_of_det_lem_62 h B, ← eq_of_det_lem_17 h, ← c]
    exact hA _ ((c _).2 (by rwa [eq_of_det_lem_62 h]))
  · rw [c, eq_of_det_lem_17 h]
    exact hA _ ((c _).1 hB)
theorem iff_of_det_lem_3 {h_step_24355 h_step_6904 : Lie G} (h : IsUnit α.det) (c : aux_sym_8668 α 𝔩 𝔪) (c' : aux_sym_8668 α h_step_24355 h_step_6904) : 𝔩 ≤ h_step_24355 ↔ 𝔪 ≤ h_step_6904 :=
  ⟨fun hl B hB => by
    rw [← eq_of_det_lem_62 h B] at hB ⊢
    exact (c' _).1 (hl ((c _).2 hB)), fun hm A hA => (c' _).2 (hm ((c _).1 hA))⟩
theorem aux_eq_lem_16242 (γ : aux_sym_5458 G) : (aux_sym_345 γ.1)⁻¹ = aux_sym_345 γ⁻¹.1 := Matrix.inv_eq_right_inv (by
  refine (eq_of_matrix_lem_329 ℚ _ _).symm.trans ?_
  rw [← Submonoid.coe_mul, mul_inv_cancel]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one)
end
theorem det_lem_19 {α : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) : IsUnit α.det := SymplecticGroup.symplectic_det h.1

variable (m1 : auxDef_11792) {𝔨 𝔪 : Lie (g + r)} {c : ℚ} {a : AuxNs196 g ℚ} {v : aux_sym_8656 g r ℚ} {S : AuxNs4330 r ℚ}
include m1
theorem aux_iff_lem_698 {A : AuxNs196 (g + r) ℚ} : auxDef_2505 A ↔ ∃ c a v S, aux_sym_2941 a ∧ S.IsSymm ∧ A = aux_sym_241 c a v S :=
  ⟨fun ⟨h, c, hc⟩ => ⟨-c, ((m1 g r).2.1 ℚ A (-c)).1 ⟨h, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩
theorem aux_lem_8514 (h : auxDef_2505 (aux_sym_241 c a v S)) : aux_sym_2941 a ∧ S.IsSymm := by
  obtain ⟨c', a', v', S', h1, h2, e⟩ := (aux_iff_lem_698 m1).1 h
  obtain ⟨-, rfl, -, rfl⟩ := (aux_lem_4175 _ _ _ _ _ _ _ _ m1).1 e
  exact ⟨h1, h2⟩
theorem aux_iff_lem_2098 : v ∈ aux_decl_233 𝔨 ↔ aux_sym_241 0 0 v 0 ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (linearMapDef_123 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem aux_iff_lem_1600 : S ∈ aux_decl_287 𝔨 ↔ aux_sym_241 0 0 0 S ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (linearMapDef_123 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem aux_iff_lem_178 (hp : ∀ A ∈ 𝔨, auxDef_2505 A) : a ∈ aux_decl_421 𝔨 ↔ aux_sym_241 0 a 0 0 ∈ 𝔨 := ⟨fun h => (LieSubalgebra.lieSpan_le
  (K := ⟨𝔨.toSubmodule.comap (linearMapDef_123 ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _), fun {x y} hx hy => by
    have h1 : ⁅aux_sym_241 0 x 0 0, aux_sym_241 0 y 0 0⁆ ∈ 𝔨 := 𝔨.lie_mem hx hy
    rw [aux_lem_16282 _ _ _ _ _ _ m1 (aux_lem_8514 m1 (hp (aux_sym_241 0 x 0 0) hx)).1 (aux_lem_8514 m1 (hp (aux_sym_241 0 y 0 0) hy)).1] at h1
    simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, aux_eq_zero_lem_1303] at h1
    exact h1⟩)).2 (fun _ h => h) h, fun h => LieSubalgebra.subset_lieSpan h⟩
theorem aux_sym_6678 (hp : ∀ A ∈ 𝔨, auxDef_2505 A) (hw : aux_sym_237 g r ∈ 𝔨.normalizer) (h : aux_sym_241 c a v S ∈ 𝔨) :
    aux_sym_241 c a 0 0 ∈ 𝔨 ∧ v ∈ aux_decl_233 𝔨 ∧ S ∈ aux_decl_287 𝔨 := by
  have key : ∀ c a v S, aux_sym_241 c a v S ∈ 𝔨 → aux_sym_241 0 0 v ((2 : ℚ) • S) ∈ 𝔨 := fun c a v S h => by
    have h1 := (𝔨.mem_normalizer_iff' _).1 hw _ h
    rw [aux_sym_237, aux_lem_16282 _ _ _ _ _ _ m1 (aux_lem_8514 m1 (hp _ h)).1 aux_lem_26010] at h1
    simpa only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, aux_eq_zero_lem_1303, one_smul, mul_one] using h1
  have h1 := key _ _ _ _ h
  have h2 := 𝔨.sub_mem (key _ _ _ _ h1) h1
  rw [aux_lem_32800 _ _ _ _ _ _ _ _ m1, two_smul ℚ (_ • S), add_sub_cancel_right, sub_self, sub_self, sub_self] at h2
  have h3 := 𝔨.sub_mem h1 h2
  rw [aux_lem_32800 _ _ _ _ _ _ _ _ m1, sub_self, sub_self, sub_self, sub_zero] at h3
  have h4 := (Submodule.smul_mem_iff _ two_ne_zero).1 ((aux_iff_lem_1600 m1).2 h2)
  have h5 := 𝔨.sub_mem (𝔨.sub_mem h h3) ((aux_iff_lem_1600 m1).1 h4)
  simp only [aux_lem_32800 _ _ _ _ _ _ _ _ m1, sub_self, sub_zero] at h5
  exact ⟨h5, (aux_iff_lem_2098 m1).2 h3, h4⟩
theorem aux_sym_7224 (h : aux_sym_241 c a 0 0 ∈ 𝔨) (aux_sym_6589 : v ∈ aux_decl_233 𝔨) (hS : S ∈ aux_decl_287 𝔨) : aux_sym_241 c a v S ∈ 𝔨 := by
  simpa only [aux_sym_7463 _ _ _ _ _ _ _ _ m1, add_zero, zero_add] using
    𝔨.add_mem (𝔨.add_mem h ((aux_iff_lem_2098 m1).1 aux_sym_6589)) ((aux_iff_lem_1600 m1).1 hS)
def aux_sym_852 (p : Submodule ℚ ℚ) (q : Submodule ℚ (AuxNs196 g ℚ)) (s : Submodule ℚ (aux_sym_8656 g r ℚ)) : Submodule ℚ (AuxNs196 (g + r) ℚ) :=
  (p.prod (q.prod (s.prod ⊤))).map (linearMapDef_123 ℚ m1)
theorem aux_iff_lem_1656 {p q s} {A : AuxNs196 (g + r) ℚ} : A ∈ aux_sym_852 m1 p q s ↔ ∃ c ∈ p, ∃ a ∈ q, ∃ v ∈ s, ∃ S, aux_sym_241 c a v S = A :=
  ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2.1, _, h.2.2.1, _, e⟩,
    fun ⟨c, h1, a, h2, v, h3, S, e⟩ => ⟨(c, a, v, S), ⟨h1, h2, h3, trivial⟩, e⟩⟩

variable (aux_sym_1112 : auxDef_12460) {γ : AuxNs196 g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : aux_sym_8656 g r ℚ) {s : AuxNs4330 r ℚ} (hs : s.IsSymm)
include aux_sym_1112 hγ hs
omit m1 in
theorem aux_lem_23128 : aux_decl_405 (aux_sym_175 γ b s) := (((aux_sym_1112 g r).1 ℚ).1 _).2 ⟨γ, hγ, b, s, hs, rfl⟩
omit m1 in
theorem aux_lem_19807 (c : ℚ) (ha : aux_sym_2941 a) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) : aux_sym_175 γ b s * aux_sym_241 c a v S * (aux_sym_175 γ b s)⁻¹ =
    aux_sym_241 c (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + c • b)
      (S + aux_sym_6869 b (γ * v) - (2 : ℚ)⁻¹ • aux_sym_6869 b (γ * a * γ⁻¹ * b) + (2 * c) • s) := by
  rw [(((aux_sym_1112 g r).1 ℚ).2.2 γ hγ b s).2.2 c a v S ha, mul_nonsing_inv_cancel_right _ _ (det_lem_19 (aux_lem_23128 aux_sym_1112 hγ b hs))]
omit m1 in
theorem aux_lem_6682 (c : ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) : aux_sym_175 γ b s * aux_sym_241 c 0 v S * (aux_sym_175 γ b s)⁻¹ =
    aux_sym_241 c 0 (γ * v + c • b) (S + aux_sym_6869 b (γ * v) + (2 * c) • s) := by
  simp only [aux_lem_19807 aux_sym_1112 hγ b hs c aux_lem_26010, Matrix.mul_zero, Matrix.zero_mul, sub_zero, aux_eq_zero_lem_1303, smul_zero]
theorem aux_decl_16 (hp : ∀ A ∈ 𝔨, auxDef_2505 A) (aux_sym_4629 : aux_sym_8668 (aux_sym_175 γ b s) 𝔨 𝔪) (h : aux_sym_241 c a v S ∈ 𝔪) : ∃ v' S',
    aux_sym_241 c (γ⁻¹ * a * γ) v' S' ∈ 𝔨 ∧ aux_sym_241 c (γ⁻¹ * a * γ) v' S' = (aux_sym_175 γ b s)⁻¹ * aux_sym_241 c a v S * aux_sym_175 γ b s ∧
      (c = 0 → a = 0 → v' = γ⁻¹ * v ∧ (v = 0 → S' = S)) := by
  have hu := det_lem_19 (aux_lem_23128 aux_sym_1112 hγ b hs)
  have hu' := SymplecticGroup.symplectic_det hγ
  have h1 := (aux_sym_4629 ((aux_sym_175 γ b s)⁻¹ * aux_sym_241 c a v S * aux_sym_175 γ b s)).2 (by rwa [eq_of_det_lem_62 hu])
  obtain ⟨c', a', v', S', h2, -, e⟩ := (aux_iff_lem_698 m1).1 (hp _ h1)
  have e1 := eq_of_det_lem_62 hu (aux_sym_241 c a v S)
  rw [e, aux_lem_19807 aux_sym_1112 hγ b hs c' h2] at e1
  have e2 : aux_sym_241 c' a' v' S' = aux_sym_241 c a' v' S' :=
    (aux_lem_4175 _ _ _ _ _ _ _ _ m1).2 ⟨((aux_lem_4175 _ _ _ _ _ _ _ _ m1).1 e1).1, rfl, rfl, rfl⟩
  have aux_sym_7858 := eq_of_det_lem_62 hu (aux_sym_241 c a v S)
  rw [e, e2, aux_lem_19807 aux_sym_1112 hγ b hs c h2, aux_lem_4175 _ _ _ _ _ _ _ _ m1] at aux_sym_7858
  obtain ⟨-, a1, a2, a3⟩ := aux_sym_7858
  have aux_sym_6438 : γ⁻¹ * a * γ = a' := by
    rw [← a1, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu', nonsing_inv_mul_cancel_left _ _ hu']
  rw [aux_sym_6438]
  refine ⟨v', S', e2 ▸ e ▸ h1, (e.trans e2).symm, ?_⟩
  rintro rfl rfl
  simp only [a1, Matrix.zero_mul, sub_zero, zero_smul, add_zero, aux_eq_zero_lem_1303, smul_zero, mul_zero] at a2 a3
  refine ⟨by rw [← a2, nonsing_inv_mul_cancel_left _ _ hu'], fun h0 => ?_⟩
  rwa [a2, h0, aux_eq_zero_lem_1303, add_zero] at a3

end aux_sym_2832.aux_sym_6390
