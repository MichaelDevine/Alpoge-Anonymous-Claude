import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt3
import Proofs.Matrix.MatrixDetSubgroupDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_3964
open Matrix Complex aux_sym_9078 Filter Topology Metric MvPolynomial aux_sym_2832.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_lem_7145 {m n m' n' : Type} (φ : Matrix m n ℚ → Matrix m' n' ℚ)
    (hφ : ∀ i j, (∀ A, φ A i j = 0) ∨ ∃ a b, ∀ A, φ A i j = A a b) {U : Submodule ℚ (Matrix m n ℚ)}
    {U' : Submodule ℚ (Matrix m' n' ℚ)} {N : ℕ} (h : AuxNs4273 U N) (e : ∀ A', A' ∈ U' ↔ ∃ A ∈ U, A' = φ A) : AuxNs4273 U' N := by
  have lin : IsLinearMap ℚ φ := ⟨fun A B => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z],
    fun c A => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z]⟩
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := (e _).1 hA'
  refine (Submodule.mem_comap (f := lin.mk' φ) (x := A)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, b, rfl⟩
  have : ∀ i j, ∃ z : ℤ, |z| ≤ N ∧ (z : ℚ) = φ (B.map Int.cast) i j := fun i j => by
    rcases hφ i j with z | ⟨a, c, z⟩
    exacts [⟨0, by simp, by simp [z]⟩, ⟨B a c, b a c, (z (B.map Int.cast)).symm⟩]
  choose B' aux_sym_8407 aux_sym_6691 using this
  exact Submodule.subset_span ⟨(e _).2 ⟨_, a, rfl⟩, Matrix.of B', aux_sym_8407, Matrix.ext aux_sym_6691⟩
theorem aux_lem_28905 (l : aux_sym_3875) (g : ℕ) {𝔲 : Sub r} {N : ℕ} (h : AuxNs4273 𝔲 N) : aux_sym_1601 (aux_decl_215 g 𝔲) N := by
  refine ⟨1, aux_sym_9218 l (M := 0) (one_mem _), le_trans (aux_lem_7145 (U' := (aux_decl_215 g 𝔲).toSubmodule) (aux_sym_241 0 0 (0 : aux_sym_8656 g r ℚ))
    (fun i j => ?_) h ((l.aux_sym_1008 g r).2.2.1 𝔲)) (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨a, B, b, ?_⟩)⟩
  · obtain ⟨i | i | i, rfl⟩ := (aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
      first
      | (refine .inl fun A => ?_; simp [aux_sym_241, aux_sym_7739]; done)
      | (refine .inr ⟨i, j, fun A => ?_⟩; simp [aux_sym_241, aux_sym_7739])
  · rw [inv_one, show aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul,
      Matrix.mul_one]
    exact c

theorem aux_iff_lem_641 (G : AuxStruct184) (l : aux_sym_3875) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hs : AuxNs4273 𝔲 N₀) : ∀ (𝔥 : Lie (g + r)) T₀ N, aux_sym_7570 𝔥 T₀ → aux_sym_1601 𝔥 N →
    ∃ h_step_36266, aux_sym_1601 h_step_36266 (N + N₀) ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_7570 h_step_36266 T ↔ ∃ T' ∈ aux_sym_179 (aux_decl_215 g 𝔲) T, aux_sym_7570 𝔥 T' := by
  obtain ⟨a1, -, a3, -⟩ := l.aux_sym_1008 g r
  obtain ⟨γ₀, aux_sym_6713, g1⟩ := aux_lem_28905 l g hs
  have ce : ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → ∀ A ∈ aux_decl_215 g 𝔲, aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1 = A := fun γ h A hA => by
    obtain ⟨S, -, rfl⟩ := (a3 𝔲 A).1 hA
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.fld_164 g r).2.2.1 γ h
    have := (((l.fld_164 g r).1 ℚ).2.2 _ ((G.f.fld_1768 g).2.1 γ₀).1 (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)).2.2 0 0 0 S
      (by simp [aux_sym_2941])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← aux_sym_2869, mul_inv_cancel]
    simp [aux_sym_6869, aux_sym_345]
  intro 𝔥 T₀ N h ⟨γ, s1, s2⟩
  have nm := aux_lem_6522 l 𝔲 h.2.1
  obtain ⟨h_step_36266, e⟩ : ∃ h_step_36266 : Lie (g + r), h_step_36266.toSubmodule = (aux_decl_215 g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((aux_decl_215 g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : aux_decl_215 g 𝔲 ≤ h_step_36266 := fun _ h => e.ge (Submodule.mem_sup_left h)
  have aux_sym_1247 : 𝔥 ≤ h_step_36266 := fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨𝔭, p1, -⟩ := (l.fld_1691 g r).2.1
  refine ⟨h_step_36266, ⟨γ, s1, e.trans_le (sup_le (g1.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨l1 a, B, fun i j =>
    (b i j).trans (by omega), by rw [c, ce _ aux_sym_6713 A a, ce _ s1 A a]⟩)) (s2.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ =>
      ⟨aux_sym_1247 a, B, fun i j => (b i j).trans (by omega), c⟩)))⟩, fun T hT => ⟨fun a => ?_, fun ⟨T', a, b⟩ => ⟨hT, fun A hA =>
        (p1 A).1 (e.trans_le (sup_le (c := 𝔭.toSubmodule) (fun B hB => (p1 B).2 ((((l.fld_1691 g r).2.2 T hT).2.2.2.2.2 𝔲
          hu).2.1.2.1 B hB)) fun B hB => (p1 B).2 (h.2.1 B hB)) hA), by
      simpa using sub_mem (aux_lem_27600 aux_sym_1247 b.2.2) (aux_lem_27600 l1 a.2)⟩⟩⟩
  obtain ⟨Y, aux_sym_2778, Y', y2, h_step_28263⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := aux_sym_13 (aux_decl_215 g 𝔲) ⊔ aux_sym_13 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show toC (a + b) = toC a + toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) a.2.2)
  have z : ∀ t (S S' : AuxNs4330 r ℂ), aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) S + t • aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) S' = aux_sym_241 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, aux_sym_8407, rfl⟩ : ∃ S : AuxNs4330 r ℂ, S.IsSymm ∧ Y = aux_sym_241 0 0 0 S := by
    clear h_step_28263
    induction aux_sym_2778 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
        simp [toC, aux_sym_241, aux_sym_7739]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := (l.fld_558 g r).2.1 _ hT.2 (aux_sym_4028 T) _ (((l.fld_558 g r).1 T hT).2.1.add (aux_sym_8407.smul (I / 2)))
  have aux_sym_4544 := (l.aux_sym_8447 g r _ c1).2.2.1
  rw [c2, aux_sym_10146, aux_sym_10046, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at aux_sym_4544
  have aux_sym_6327 := aux_sym_4544.trans (Eq.trans (by simp [aux_sym_358]) ((congrArg (· + (-1 : ℂ) • aux_sym_241 0 0 0 S) (l.aux_sym_8447 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [aux_sym_6327, add_sub_cancel_left]; exact Submodule.smul_mem _ _ aux_sym_2778⟩, c1, h.2.1, by
    rw [aux_sym_6327, ← h_step_28263]; simpa using y2⟩

theorem aux_iff_lem_524 (G : AuxStruct184) (l : aux_sym_3875) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hn : AuxNs4273 𝔲 N₀) (g₁ r₁ : ℕ) :
    ∀ (𝔥 : Lie ((g₁ + g) + (r₁ + r))) X N, aux_sym_7570 𝔥 X → aux_sym_1601 𝔥 N → ∃ h_step_36266, aux_sym_1601 h_step_36266 (N + N₀) ∧ ∀ s ∈ aux_sym_10858 g₁ r₁, ∀ T ∈ aux_sym_10858 g r,
      aux_sym_7570 h_step_36266 (aux_sym_2836 s T) ↔ ∃ T' ∈ aux_sym_179 (aux_decl_215 g 𝔲) T, aux_sym_7570 𝔥 (aux_sym_2836 s T') := by
  have hu' : ∀ S ∈ 𝔲.map (aux_sym_3150 ℚ r₁ r), S.IsSymm := by
    rintro _ ⟨S, h, rfl⟩
    exact (IsSymm.fromBlocks isSymm_zero transpose_zero (hu S h)).submatrix _
  have e1 : aux_sym_9204 ℂ (𝔲.map (aux_sym_3150 ℚ r₁ r)) = (aux_sym_9204 ℂ 𝔲).map (aux_sym_3150 ℂ r₁ r) := by
    rw [aux_sym_9204, aux_sym_9204, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    refine congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun S => Matrix.ext fun i j => ?_)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [aux_sym_3150]
  have e2 : ∀ (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) S, aux_sym_2836 s (T + aux_sym_161 g S) = aux_sym_2836 s T + aux_sym_161 (g₁ + g) (aux_sym_3150 ℂ r₁ r S) :=
    fun s T S => by
      rw [← one_smul ℂ (aux_sym_161 g S), eq_of_complex_lem_81, one_smul]
      congr 1
      ext i j
      obtain ⟨i | i, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective j <;>
        rw [aux_sym_2836, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;>
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [aux_sym_3150, aux_sym_161, aux_sym_6586]
  have hn' : AuxNs4273 (𝔲.map (aux_sym_3150 ℚ r₁ r)) N₀ := aux_lem_7145 (aux_sym_3150 ℚ r₁ r) (fun i j => by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    exacts [.inl fun A => by simp [aux_sym_3150], .inl fun A => by simp [aux_sym_3150], .inl fun A => by simp [aux_sym_3150],
      .inr ⟨i, j, fun A => by simp [aux_sym_3150]⟩]) hn fun A => exists_congr fun _ => and_congr_right' eq_comm
  refine fun 𝔥 X N h1 h2 => (aux_iff_lem_641 G l hu' hn' 𝔥 X N h1 h2).imp fun h_step_36266 h => ⟨h.1, fun s hs T hT => ?_⟩
  have m := ((l.fld_172 g₁ r₁ g r).1 s T).1.2 ⟨hs, hT⟩
  rw [h.2 _ m, (((l.fld_1691 _ _).2.2 _ m).2.2.2.2.2 _ hu').2.2.2, (((l.fld_1691 _ _).2.2 _ hT).2.2.2.2.2 _ hu).2.2.2, e1]
  exact ⟨fun ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, b⟩ => ⟨_, ⟨S, a, rfl⟩, e2 s T S ▸ b⟩,
    fun ⟨_, ⟨S, a, rfl⟩, b⟩ => ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, e2 s T S ▸ b⟩⟩

theorem eq_of_finset_lem_46 (G : AuxStruct184) (l : aux_sym_3875) (X : aux_sym_2832.B.aux_sym_190) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {𝔲 : Sub r}
    (Z : aux_sym_4509 g r M 𝔲) {γ : aux_sym_5458 (g + r)} (hγ : AuxNs3229 γ) : ∃ Z' : aux_sym_4509 g r M 𝔲, (∀ i, (Z'.β' i).degree = 4 * M * (Z.β' i).degree) ∧ ∀ δ ∈ aux_sym_5353 g r M, ∀ T ∈ Z.AuxStruct4 ∩ Z.Z,
      aux_sym_47 (γ * δ).1 T ∈ Z'.AuxStruct4 ∩ Z'.Z := by
  obtain ⟨π, n, h2⟩ := X.complex_ne_zero_lem_47 hM hd hγ
  have h1 : ∀ k, ex (n k / (4 * M)) ^ (4 * M) = 1 := fun k => by
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [aux_sym_2832.B.aux_lem_4512, ← aux_sym_2832.B.aux_lem_5761 (n k)]
    congr 1
    push_cast
    field_simp
  have e0 : 0 < 4 * M := by omega
  generalize 4 * M = e at h1 e0 ⊢
  have t := aux_sym_2832.N.aux_sym_8248 (fun _ : aux_sym_6554 r => π) e
  refine ⟨⟨_, _, fun i => (t _).1.trans ((congrArg _ (Z.deg i)).trans (t _).1.symm), fun S hS a => Z.ind S hS fun i =>
    ⟨Z.deg i, fun S' b => mul_left_cancel₀ (Nat.cast_ne_zero.2 e0.ne') (((t _).2.1 fun o => aux_sym_317 o ⬝ᵥ S' *ᵥ aux_sym_317 o).symm.trans
      (((a i).2 S' b).trans ((t _).2.1 fun o => aux_sym_317 o ⬝ᵥ S' *ᵥ aux_sym_317 o)))⟩⟩, fun i => (t _).1, fun δ hδ T ⟨⟨a, b⟩, c⟩ => ?_⟩
  obtain ⟨d1, d2⟩ := (aux_sym_9404.mem δ).1 hδ
  obtain ⟨u, -, d3⟩ := d2 T a
  obtain ⟨s, -, aux_sym_5663⟩ := h2 _ (aux_sym_9938 G l d1 a)
  rw [← aux_sym_10662 G l d1 hγ a, d3] at aux_sym_5663
  have m := aux_sym_9938 G l (aux_sym_7901 l hγ d1) a
  have aux_sym_6133 : ∀ k : aux_sym_3063 g r M, co M (aux_sym_47 (γ * δ).1 T) (k.1, π k.2) ^ e = (s * u) ^ e * co M T k ^ e := fun k => by
    rw [aux_sym_5663, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow, h1, mul_one, mul_pow, mul_pow, mul_assoc]
  have aux_sym_7310 : (s * u) ^ e ≠ 0 := fun z => ((aux_sym_9404.off _ m).2 none).elim fun k hk => pow_ne_zero e hk (by
    simpa [z] using aux_sym_6133 (none, π.symm k))
  have h_step_52562 := fun β => (t β).2.2 _ _ _ aux_sym_6133
  exact ⟨⟨m, fun i => ⟨(h_step_52562 _).trans_ne (mul_ne_zero (pow_ne_zero _ aux_sym_7310) (pow_ne_zero _ (b i).1)), (h_step_52562 _).trans_ne
    (mul_ne_zero (pow_ne_zero _ aux_sym_7310) (pow_ne_zero _ (b i).2))⟩⟩, m, funext fun i => (h_step_52562 _).trans
      ((congrArg₂ (_ ^ · * · ^ e) (Z.deg i) (congrFun c.2 i)).trans (h_step_52562 _).symm)⟩

end aux_sym_2832.aux_sym_3964
