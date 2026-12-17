import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.MatrixSubmoduleNs9
open Matrix

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {g : ℕ}

theorem norm_le_of_submodule_linear_map_lem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E →ₗ[ℝ] F) (U : Submodule ℝ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e u, u ∈ U → ∃ a, f a ∈ U ∧ ‖e - a‖ ≤ C * ‖f e - u‖ := by
  obtain ⟨A', hA'⟩ := (U.comap f).exists_isCompl
  let T : (A' × U) →ₗ[ℝ] F :=
    f.comp (A'.subtype.comp (LinearMap.fst ℝ A' U)) - U.subtype.comp (LinearMap.snd ℝ A' U)
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a, u⟩ h
    have h1 : f a = u := by simpa [T, sub_eq_zero] using h
    have ha : (a : E) ∈ U.comap f := by simp [Submodule.mem_comap, h1]
    have ha0 : (a : E) = 0 := Submodule.disjoint_def.1 hA'.disjoint _ ha a.2
    have hu0 : (u : F) = 0 := by rw [← h1, ha0, map_zero]
    exact Prod.ext (Subtype.ext ha0) (Subtype.ext hu0)
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hT
  refine ⟨K, K.2, fun e u hu => ?_⟩
  have he : e ∈ U.comap f ⊔ A' := by rw [hA'.sup_eq_top]; trivial
  obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 he
  have hua : u - f a ∈ U := U.sub_mem hu ha
  refine ⟨a, ha, ?_⟩
  have key : ‖(((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U)) : A' × U)‖ ≤
      K * ‖T ((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U))‖ := by
    simpa using hK.le_mul_norm_sub ((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U)) 0
  have h1 : ‖a'‖ ≤ ‖(((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U)) : A' × U)‖ := by
    refine le_trans ?_ (norm_fst_le _)
    simp
  have h2 : T ((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U)) = f (a + a') - u := by
    simp [T, map_add]
    abel
  rw [h2] at key
  simpa using h1.trans key

theorem matrix_norm_eq_zero_of_submodule_lem (U : Submodule ℝ (AuxNs196 g ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Finset (Fin g)) (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm →
      (∀ i j, i ∉ I ∨ j ∉ I → Y i j = 0) → ∀ u ∈ U, ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧
        (∀ i j, i ∉ I ∨ j ∉ I → S i j = 0) ∧ aux_sym_209 S ∈ U ∧ ‖Y - S‖ ≤ C * ‖aux_sym_209 Y - u‖ := by
  have hI : ∀ I : Finset (Fin g), ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm →
      (∀ i j, i ∉ I ∨ j ∉ I → Y i j = 0) → ∀ u ∈ U, ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧
        (∀ i j, i ∉ I ∨ j ∉ I → S i j = 0) ∧ aux_sym_209 S ∈ U ∧ ‖Y - S‖ ≤ C * ‖aux_sym_209 Y - u‖ := by
    intro I
    let P : Matrix (Fin g) (Fin g) ℝ → Matrix (Fin g) (Fin g) ℝ :=
      fun S => Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (S i j + S j i) / 2 else 0
    let f : Matrix (Fin g) (Fin g) ℝ →ₗ[ℝ] AuxNs196 g ℝ × Matrix (Fin g) (Fin g) ℝ :=
      { toFun := fun S => (aux_sym_209 S, S - P S)
        map_add' := by
          intro S T
          refine Prod.ext ?_ ?_
          · ext i j
            rcases i with i | i <;> rcases j with j | j <;> simp [aux_sym_209]
          · ext i j
            simp only [P, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Prod.snd_add]
            split_ifs <;> ring
        map_smul' := by
          intro r S
          refine Prod.ext ?_ ?_
          · ext i j
            rcases i with i | i <;> rcases j with j | j <;> simp [aux_sym_209]
          · ext i j
            simp only [P, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Prod.smul_snd,
              smul_eq_mul, RingHom.id_apply]
            split_ifs <;> ring }
    obtain ⟨C, aux_sym_9176, hC⟩ := norm_le_of_submodule_linear_map_lem f (U.prod ⊥)
    refine ⟨C, aux_sym_9176, fun Y hY h_step_31497 u hu => ?_⟩
    obtain ⟨S, hSU, hS⟩ := hC Y (u, 0) (Submodule.mem_prod.2 ⟨hu, Submodule.zero_mem _⟩)
    obtain ⟨h_step_47920, h_step_28208⟩ := Submodule.mem_prod.1 hSU
    have hSP : S = P S := by
      have : S - P S = 0 := by simpa [f] using h_step_28208
      exact sub_eq_zero.1 this
    have h_step_37668 : ∀ i j, S i j = if i ∈ I ∧ j ∈ I then (S i j + S j i) / 2 else 0 := by
      intro i j
      exact congrFun (congrFun hSP i) j
    have h_step_28053 : Y - P Y = 0 := by
      ext i j
      simp only [P, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply]
      have hji : Y j i = Y i j := by
        rw [← Matrix.transpose_apply Y j i, hY]
      split_ifs with h
      · rw [hji]; ring
      · have : i ∉ I ∨ j ∉ I := by tauto
        rw [h_step_31497 i j this]; ring
    refine ⟨S, ?_, ?_, h_step_47920, ?_⟩
    · ext i j
      rw [Matrix.transpose_apply]
      have h1 := h_step_37668 i j
      have h2 := h_step_37668 j i
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj] at h1 h2 <;> linarith
    · intro i j hij
      rw [h_step_37668 i j]
      have : ¬ (i ∈ I ∧ j ∈ I) := by tauto
      simp [this]
    · have h_step_47080 : f Y - (u, 0) = (aux_sym_209 Y - u, 0) := by
        change (aux_sym_209 Y, Y - P Y) - (u, 0) = (aux_sym_209 Y - u, 0)
        rw [h_step_28053]
        simp
      rw [h_step_47080] at hS
      simpa [Prod.norm_def] using hS
  choose C aux_sym_9176 hC using hI
  refine ⟨∑ I, C I, Finset.sum_nonneg fun I _ => aux_sym_9176 I, fun I Y hY h_step_31497 u hu => ?_⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := hC I Y hY h_step_31497 u hu
  refine ⟨S, h1, h2, h3, h4.trans ?_⟩
  gcongr
  exact Finset.single_le_sum (fun J _ => aux_sym_9176 J) (Finset.mem_univ I)

end aux_sym_9078.MatrixSubmoduleNs9
