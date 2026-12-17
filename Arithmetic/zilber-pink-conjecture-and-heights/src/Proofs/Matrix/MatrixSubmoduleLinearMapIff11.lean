import Proofs.Matrix.MatrixDetSubmoduleMem3
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_8961
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_iff_lem_40 (m1 : auxDef_11792) {𝔫 : Lie g} {B : Submodule ℚ (aux_sym_8656 g r ℚ)} {L : Sub r} (h : AuxNs2322 𝔫 B L) (A : AuxNs196 (g + r) ℚ) :
    A ∈ mk false 𝔫 B L ↔ ∃ a ∈ 𝔫, ∃ v ∈ B, ∃ S ∈ L, A = aux_sym_241 0 a v S := by
  rw [((m1 g r).2.2.2 false 𝔫 B L h).1]
  exact ⟨fun ⟨c, hc, h⟩ => hc rfl ▸ h, fun h => ⟨0, fun _ => rfl, h⟩⟩
theorem aux_eq_lem_4327 (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) :
    aux_sym_2832.toC (aux_sym_241 0 a v S) = aux_sym_241 0 (aux_sym_2832.toC a) (v.map Rat.cast) (S.map Rat.cast) := by rw [complex_eq_lem_538, Rat.cast_zero]
theorem matrix_complex_eq_zero_lem_12 {m n : Type} : (0 : Matrix m n ℚ).map (Rat.cast : ℚ → ℂ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem aux_eq_zero_lem_203 : aux_sym_2832.toC (0 : AuxNs196 g ℚ) = 0 := matrix_complex_eq_zero_lem_12
theorem aux_lem_20678 {G : ℕ} (T : aux_sym_3628 G) (x y : AuxNs196 G ℂ) : ev T (x - y) = ev T x - ev T y := by
  simp only [ev, Matrix.mul_sub, Matrix.sub_mul]

theorem complex_eq_zero_lem_7 (m1 : auxDef_11792) (aux_sym_3185 : auxDef_11251) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {ζ : AuxNs196 g ℂ} (h1 : aux_sym_2941 ζ)
    (h2 : ζ * aux_sym_267 (aux_sym_822 (aux_sym_358 T)) = aux_sym_267 (aux_sym_822 (aux_sym_358 T)) * ζ) :
    ev T (aux_sym_241 0 ζ (-(ζ * aux_sym_267 (aux_sym_4028 T))) (-((2 : ℂ)⁻¹ • aux_sym_6869 (aux_sym_267 (aux_sym_4028 T)) (ζ * aux_sym_267 (aux_sym_4028 T))))) = 0 := by
  obtain ⟨aux_sym_5336, -, aux_sym_5555, -⟩ := aux_sym_3185 g r T hT
  have aux_sym_5952 : aux_sym_2941 (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) := aux_lem_26333 hT.2.1
  rw [aux_lem_7235] at aux_sym_5555
  generalize aux_sym_267 (aux_sym_4028 T) = u at *
  generalize aux_sym_267 (aux_sym_822 (aux_sym_358 T)) = j at *
  have h3 : aux_sym_6869 (ζ * u) (j * u) = 0 := by
    have h4 : aux_sym_6869 (ζ * u) (j * u) = -aux_sym_6869 (ζ * u) (j * u) := by
      conv_lhs => rw [aux_eq_lem_15555 h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← aux_eq_lem_15555 aux_sym_5952, aux_eq_lem_1383]
    exact (smul_eq_zero.1 ((two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.2 h4))).resolve_left two_ne_zero
  have h4 : aux_sym_241 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • aux_sym_6869 u (ζ * u))) * aux_sym_8744 T =
      aux_sym_8744 T * aux_sym_241 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • aux_sym_6869 u (ζ * u))) := by
    rw [← sub_eq_zero, aux_sym_5555, aux_lem_16282 m1 h1 aux_sym_5952, ← aux_eq_zero_lem_727]
    congr 1
    · rw [h2, sub_self]
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
      module
    · rw [aux_eq_lem_1383 u, ← aux_eq_lem_14275 (-(ζ * u)), map_sub, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        aux_eq_lem_14275, aux_eq_lem_14275, h3]
      module
  rw [aux_lem_29810 aux_sym_5336, Matrix.sub_mul, ← h4, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_one (I • _), Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.mul_sub, Matrix.mul_assoc, aux_lem_21552 aux_sym_5336, Matrix.mul_zero]

theorem aux_lem_5198 : auxDef_12948 := by
  intro m1 aux_sym_3185 aux_sym_6905 aux_sym_9828 aux_sym_10563 g r 𝔫 B L T H aux_sym_9805 hN aux_sym_3853 hH hUp hM
  have hT : T ∈ aux_sym_10858 g r := hN.1
  obtain ⟨n0, -, aux_sym_6544⟩ := ((aux_sym_6905 g r T hT).2.1 𝔫 B L aux_sym_9805).2.1 hN
  have z0 : aux_sym_2941 (0 : AuxNs196 g ℂ) := aux_lem_26010
  have h_step_39938 : ∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, aux_sym_2941 a := fun a ha => of_complex_lem_507 aux_sym_9805.1 ha
  have hA1 : ∀ A ∈ mk false 𝔫 B L, ∀ x ∈ H, aux_sym_2832.toC A * x - x * aux_sym_2832.toC A ∈ H := fun A hA x hx => by
    obtain ⟨a, v, S, h1, h2, rfl, -⟩ := hUp x hx
    exact hM A hA H 0 a v S h1 h2 hH fun y hy => hH y hy _ hx
  have hA2 : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, ∀ v ∈ B, aux_sym_241 0 (aux_sym_2832.toC a * aux_sym_2832.toC a' - aux_sym_2832.toC a' * aux_sym_2832.toC a)
      (aux_sym_2832.toC a * v.map (Rat.cast : ℚ → ℂ)) 0 ∈ H := fun a ha a' ha' v aux_sym_6589 => by
    have h1 := hM _ ((aux_iff_lem_40 m1 aux_sym_9805 _).2 ⟨a, ha, 0, B.zero_mem, 0, L.zero_mem, rfl⟩) H 0 (aux_sym_2832.toC a')
      (v.map Rat.cast) 0 (aux_lem_32027 (aux_sym_9805.1 a' ha')) isSymm_zero hH fun x hx => by
        have h2 := H.neg_mem (hA1 _ ((aux_iff_lem_40 m1 aux_sym_9805 _).2 ⟨a', ha', v, aux_sym_6589, 0, L.zero_mem, rfl⟩) x hx)
        rwa [neg_sub, aux_eq_lem_4327, matrix_complex_eq_zero_lem_12] at h2
    rwa [aux_eq_lem_4327, aux_lem_15513 m1 (aux_lem_32027 (aux_sym_9805.1 a ha)) (aux_lem_32027 (aux_sym_9805.1 a' ha')), matrix_complex_eq_zero_lem_12, Matrix.mul_zero, sub_zero,
      aux_eq_zero_lem_2029] at h1
  obtain ⟨H0, h_step_8519⟩ : ∃ H0 : Submodule ℂ (AuxNs196 g ℂ), ∀ a, a ∈ H0 ↔ aux_sym_241 0 a (0 : aux_sym_8656 g r ℂ) 0 ∈ H :=
    ⟨H.comap (linearMapDef_123 m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _), fun _ => Iff.rfl⟩
  obtain ⟨N, h_step_10881⟩ : ∃ N : Submodule ℂ (aux_sym_8656 g r ℂ), ∀ x, x ∈ N ↔ aux_sym_241 0 0 x 0 ∈ H ∧
      ∀ y : aux_sym_8656 g r ℂ, (∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, a * y = 0) → aux_sym_6869 x y = 0 :=
    ⟨H.comap (linearMapDef_123 m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _) ⊓
      ⨅ (y : aux_sym_8656 g r ℂ) (_ : ∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, a * y = 0), LinearMap.ker ((matrixLinearMapDef_5 ℂ).flip y), fun x => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]; rfl⟩
  have hn : ∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, aux_sym_241 0 a (0 : aux_sym_8656 g r ℂ) 0 ∈ H := fun a ha =>
    (h_step_8519 a).1 (aux_lem_4604 H0 (fun A hA => mem_of_matrix_submodule_lem_13 H0 (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      have h1 := hA2 a ha a' ha' 0 B.zero_mem
      rw [matrix_complex_eq_zero_lem_12, Matrix.mul_zero, ← aux_sym_1751, ← aux_sym_1751, ← aux_sym_10480] at h1
      exact (h_step_8519 _).2 h1) (aux_sym_3853 A hA)) ha)
  have hact : ∀ (ζ : AuxNs196 g ℂ) (v : aux_sym_8656 g r ℂ) (S : AuxNs4330 r ℂ), aux_sym_2941 ζ →
      (∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, ζ * b = b * ζ) → aux_sym_241 0 ζ v S ∈ H → ∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, a * v ∈ N := by
    intro ζ v S h1 h2 h3 a ha
    have h4 := hH _ (hn a ha) _ h3
    rw [aux_lem_15513 m1 (h_step_39938 a ha) h1, h2 a ha, sub_self, Matrix.mul_zero, sub_zero, aux_eq_zero_lem_2029] at h4
    exact (h_step_10881 _).2 ⟨h4, fun y hy => by rw [aux_eq_lem_15555 (h_step_39938 a ha), hy a ha, aux_eq_zero_lem_1303, neg_zero]⟩
  have hst : ∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, ∀ x ∈ N, a * x ∈ N := fun a ha x hx =>
    hact 0 x 0 z0 (fun _ _ => by rw [Matrix.zero_mul, Matrix.mul_zero]) ((h_step_10881 x).1 hx).1 a ha
  have h_step_2843 : ∀ x ∈ N, ∀ x' ∈ N, aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) (aux_sym_6869 x x') ∈ H := fun x hx x' hx' => by
    have h1 := hH _ ((h_step_10881 x).1 hx).1 _ ((h_step_10881 x').1 hx').1
    rwa [aux_lem_15513 m1 z0 z0, sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_self] at h1
  have aux_sym_1319 : ∀ h ∈ H, ∃ (n ζ : AuxNs196 g ℂ) (x y : aux_sym_8656 g r ℂ) (S : AuxNs4330 r ℂ),
      h = aux_sym_241 0 (n + ζ) (x + y) S ∧ n ∈ aux_sym_2832.aux_sym_13 𝔫 ∧ aux_sym_2941 ζ ∧
      ζ * aux_sym_267 (aux_sym_822 (aux_sym_358 T)) = aux_sym_267 (aux_sym_822 (aux_sym_358 T)) * ζ ∧ (∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, ζ * b = b * ζ) ∧
      (∀ z : AuxNs196 g ℂ, (∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧
      (∀ y : aux_sym_8656 g r ℂ, (∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, a * y = 0) → ζ * y = 0) ∧ x ∈ N ∧ (∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, a * y = 0) ∧
      aux_sym_241 0 ζ y S ∈ H ∧ ∀ x ∈ N, ζ * x ∈ N := by
    intro h hh
    obtain ⟨a, v, S, h1, -, rfl, h2, h3⟩ := hUp h hh
    obtain ⟨ζ, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_sym_10563 g 𝔫 _ a n0 h1 h2 h3
    have aux_sym_9378 : ∀ y : aux_sym_8656 g r ℂ, (∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, a * y = 0) → ζ * y = 0 := fun y hy => by
      ext i j
      exact congrFun (aux_sym_7150 (fun k => y k j) fun b hb => funext fun i => congrFun (congrFun (hy b hb) i) j) i
    have h4 := H.sub_mem hh (hn _ aux_sym_5336)
    rw [aux_lem_32800 m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h4
    obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_9828 g r 𝔫 _ N v n0 fun b hb => ⟨hact ζ v S aux_sym_5555 aux_sym_9236 h4 b hb, hst b hb⟩
    have h5 := H.sub_mem h4 ((h_step_10881 _).1 aux_sym_2778).1
    rw [aux_lem_32800 m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h5
    refine ⟨a - ζ, ζ, v - y, y, S, by rw [sub_add_cancel, sub_add_cancel], aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_9378, aux_sym_2778, y2, h5,
      fun x hx => ?_⟩
    have aux_sym_10106 := hH _ h5 _ ((h_step_10881 x).1 hx).1
    rw [aux_lem_15513 m1 aux_sym_5555 z0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.zero_mul, sub_zero, aux_eq_lem_1383,
      ((h_step_10881 x).1 hx).2 y y2, neg_zero] at aux_sym_10106
    exact (h_step_10881 _).2 ⟨aux_sym_10106, fun y hy => by rw [aux_eq_lem_15555 aux_sym_5555, aux_sym_9378 y hy, aux_eq_zero_lem_1303, neg_zero]⟩
  have hw : ∀ (a : AuxNs196 g ℂ) (v : aux_sym_8656 g r ℂ) S, aux_sym_2941 a →
      aux_sym_241 0 a v S * aux_sym_241 1 0 0 0 - aux_sym_241 1 0 0 0 * aux_sym_241 0 a v S = aux_sym_241 0 0 v ((2 : ℂ) • S) := fun a v S ha => by
    rw [aux_lem_16282 m1 ha z0]; simp [aux_eq_zero_lem_1303]
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (AuxNs196 (g + r) ℂ), ∀ z, z ∈ U ↔
      ∃ h ∈ H, h * aux_sym_241 1 0 (0 : aux_sym_8656 g r ℂ) 0 - aux_sym_241 1 0 0 0 * h = z :=
    ⟨H.map (LinearMap.mulRight ℂ (aux_sym_241 1 0 0 0) - LinearMap.mulLeft ℂ (aux_sym_241 1 0 0 0)), fun _ => Iff.rfl⟩
  intro A hA
  obtain ⟨h, hh, e⟩ := (hU _).1 (hM A hA U 1 0 0 0 z0 isSymm_zero (fun k hk z hz => by
    obtain ⟨h, hh, rfl⟩ := (hU z).1 hz
    obtain ⟨n, ζ, x, y, S, rfl, a1, a2, -, aux_sym_6438, -, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807, -⟩ := aux_sym_1319 h hh
    obtain ⟨n', ζ', x', y', S', rfl, aux_sym_8407, aux_sym_6691, -, -, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029, aux_sym_1136, h_step_54903⟩ := aux_sym_1319 k hk
    have s1 : aux_sym_2941 (n' + ζ') := (matrixSubmoduleDef_12 g ℂ).add_mem (h_step_39938 _ aux_sym_8407) aux_sym_6691
    rw [hw _ _ _ ((matrixSubmoduleDef_12 g ℂ).add_mem (h_step_39938 _ a1) a2), aux_lem_15513 m1 s1 z0]
    have h1 := hH _ aux_sym_1136 _ aux_sym_6807
    rw [aux_lem_15513 m1 aux_sym_6691 a2, aux_sym_7089 ζ aux_sym_6438, sub_self, aux_sym_4226 y aux_sym_10581, aux_sym_1912 y' h_step_40029, sub_self] at h1
    refine (hU _).2 ⟨_, H.add_mem ((h_step_10881 _).1 (N.add_mem (hst _ aux_sym_8407 x a7) (h_step_54903 x a7))).1
      (H.smul_mem (2 : ℂ)⁻¹ (H.add_mem (h_step_2843 x' aux_sym_3940 x a7) h1)), ?_⟩
    rw [aux_sym_7463 m1, aux_sym_7385 m1, aux_sym_7463 m1]
    simp only [add_zero, mul_zero, smul_zero, zero_add]
    rw [hw _ _ _ z0, smul_inv_smul₀ two_ne_zero]
    congr 1
    · simp
    · simp [Matrix.mul_add, Matrix.add_mul, aux_sym_4226 y aux_sym_10581, aux_sym_10581 n' aux_sym_8407]
    · rw [← aux_eq_lem_14275 (x' + y'), map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, aux_eq_lem_14275, aux_eq_lem_14275,
        aux_eq_lem_14275, aux_eq_lem_14275, aux_eq_lem_1383 y' x, ((h_step_10881 x).1 a7).2 y' h_step_40029, ((h_step_10881 x').1 aux_sym_3940).2 y aux_sym_10581, neg_zero, add_zero,
        zero_add]) fun x hx => (hU _).2 ⟨x, hx, rfl⟩)
  obtain ⟨a, ha, v, aux_sym_6589, S, hS, rfl⟩ := (aux_iff_lem_40 m1 aux_sym_9805 A).1 hA
  obtain ⟨n, ζ, x, y, S', rfl, a1, a2, a3, -, -, aux_sym_1912, a7, -, aux_sym_6807, h_step_28555⟩ := aux_sym_1319 h hh
  rw [aux_eq_lem_4327, hw _ _ _ (aux_lem_32027 (aux_sym_9805.1 a ha)), hw _ _ _ ((matrixSubmoduleDef_12 g ℂ).add_mem (h_step_39938 _ a1) a2)] at e
  obtain ⟨-, e1, e2⟩ := aux_lem_4175 m1 e
  have aux_sym_7858 := smul_right_injective _ (two_ne_zero (α := ℂ)) e2
  have hB : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, aux_sym_2832.toC a * (aux_sym_2832.toC a' * aux_sym_267 (aux_sym_4028 T)) ∈ N := fun a ha a' ha' => by
    have h1 := complex_of_matrix_lem_11 (aux_sym_6544 a' ha')
    rw [aux_lem_7235, toR, eq_of_matrix_lem_287] at h1
    refine le_of_matrix_submodule_lem (N.comap (mulLeftLinearMap (Fin r) ℂ (aux_sym_2832.toC a))) (fun w hw => (h_step_10881 _).2 ⟨?_, fun y hy => ?_⟩) h1
    · have h2 := hA2 a ha 0 𝔫.zero_mem w hw
      rwa [aux_eq_zero_lem_203, Matrix.mul_zero, Matrix.zero_mul, sub_self] at h2
    · rw [mulLeftLinearMap_apply, aux_eq_lem_15555 (aux_lem_32027 (aux_sym_9805.1 a ha)), hy _ (aux_mem_lem_975 ha), aux_eq_zero_lem_1303, neg_zero]
  obtain ⟨y₀, aux_sym_2778, y2⟩ := aux_sym_9828 g r 𝔫 _ N (aux_sym_267 (aux_sym_4028 T)) n0 fun b hb => ⟨aux_lem_4604
    (N.comap (mulRightLinearMap (aux_sym_6975 g) ℂ (aux_sym_267 (aux_sym_4028 T)))) (fun A hA => mem_of_matrix_submodule_lem_13 _ (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      change aux_sym_2832.toC (a * a' - a' * a) * aux_sym_267 (aux_sym_4028 T) ∈ N
      rw [aux_sym_10480, aux_sym_1751, aux_sym_1751, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      exact N.sub_mem (hB a ha a' ha') (hB a' ha' a ha)) (aux_sym_3853 A hA)) hb, hst b hb⟩
  have h1 := h_step_28555 _ aux_sym_2778
  rw [Matrix.mul_sub, aux_sym_1912 y₀ y2, sub_zero] at h1
  have h2 := h_step_2843 _ aux_sym_2778 _ h1
  rw [← aux_eq_lem_14275, map_sub, LinearMap.sub_apply, aux_eq_lem_14275, aux_eq_lem_14275, aux_eq_lem_1383 y₀, ((h_step_10881 _).1 h1).2 y₀ y2, neg_zero,
    sub_zero] at h2
  refine ⟨_, H.sub_mem (H.add_mem (H.add_mem (hn _ (aux_mem_lem_975 ha)) ((h_step_10881 x).1 a7).1) aux_sym_6807)
    (H.add_mem ((h_step_10881 _).1 h1).1 (H.smul_mem (2 : ℂ)⁻¹ h2)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← aux_lem_20678, ← complex_eq_zero_lem_7 m1 aux_sym_3185 hT a2 a3, aux_eq_lem_4327, aux_sym_7385 m1, aux_sym_7463 m1, aux_sym_7463 m1, aux_sym_7463 m1,
    aux_lem_32800 m1, aux_lem_32800 m1, ← e1, ← aux_sym_7858]
  congr 2 <;> simp

end aux_sym_2832.aux_sym_5475.aux_sym_8961
