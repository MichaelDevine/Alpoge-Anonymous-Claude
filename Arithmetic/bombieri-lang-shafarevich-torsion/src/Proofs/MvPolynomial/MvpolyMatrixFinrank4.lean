import Proofs.MvPolynomial.MvpolyMatrixDet46
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}

theorem card_of_matrix_lem {l m n R : Type} [Fintype m] [NormedRing R] {P Q : ℝ} {A : Matrix l m R} {B : Matrix m n R}
    (hA : aux_sym_5701 P A) (hB : aux_sym_5701 Q B) : aux_sym_5701 (Fintype.card m * (P * Q)) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (P * Q) fun k _ => ?_).trans_eq ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k)))
  · rw [nsmul_eq_mul, Finset.card_univ]

theorem of_matrix_lem_315 {m n R : Type} [Norm R] {P Q : ℝ} {A : Matrix m n R} (hA : aux_sym_5701 P A) (h : P ≤ Q) : aux_sym_5701 Q A :=
  fun i j => (hA i j).trans h

theorem aux_lem_29775 {B : ℝ} {γ : aux_sym_5458 g} (h : aux_sym_5701 B γ.1) (h' : aux_sym_5701 B (γ⁻¹).1) : aux_sym_5701 (B ^ 2) (auxDef_6169 γ) := fun i j => by
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i.1 j.1)))

theorem finrank_le_of_submodule_lem_19 {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (U : ℕ → Submodule ℝ V)
    (h : ∀ k, U k ≤ U (k + 1)) : ∃ k ≤ Module.finrank ℝ V, U (k + 1) ≤ U k := by
  by_contra hn
  have : ∀ k ≤ Module.finrank ℝ V + 1, k ≤ Module.finrank ℝ (U k) := fun k hk => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (h k) fun h' => hn ⟨k, by omega, h'⟩)))
  have h1 := this _ le_rfl
  have h2 := Submodule.finrank_le (U (Module.finrank ℝ V + 1))
  omega

theorem aux_sym_4680 : auxDef_4595 := by
  intro aux_sym_4751 g
  obtain ⟨hmul, aux_sym_3753, -⟩ := aux_sym_4751 g
  set N := Fintype.card (aux_sym_6975 g × aux_sym_6975 g) with hN
  refine ⟨Module.finrank ℝ (aux_decl_822 g ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : aux_sym_5701 1 (1 : aux_decl_822 g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* aux_sym_5458 g, (∀ a ∈ A, aux_sym_5701 B (τ a).1 ∧ aux_sym_5701 B (τ a)⁻¹.1) → ∀ k γ, AuxNs457 A k γ →
        aux_sym_5701 (B ^ ((N + 2) * k)) (auxDef_6169 (τ γ)) ∧ aux_sym_5701 (B ^ ((N + 2) * k)) (auxDef_6169 (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, h_step_32148, rfl⟩
      suffices h : aux_sym_5701 (B ^ ((N + 2) * L.length)) (auxDef_6169 (τ L.prod)) ∧ aux_sym_5701 (B ^ ((N + 2) * L.length)) (auxDef_6169 (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨of_matrix_lem_315 h.1 this, of_matrix_lem_315 h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [aux_sym_3753] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_step_32148 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_step_32148 δ List.mem_cons_self)
        have aux_sym_10106 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨of_matrix_lem_315 (card_of_matrix_lem (aux_lem_29775 h4 h5) h2) aux_sym_10106,
          of_matrix_lem_315 (card_of_matrix_lem h3 (aux_lem_29775 h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (aux_decl_822 g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨of_matrix_lem_315 (card_of_matrix_lem (card_of_matrix_lem h2 hy) h4) ?_, of_matrix_lem_315 h2 h5, of_matrix_lem_315 h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (aux_decl_822 g ℝ) * (k + 1))])
  set o : G → aux_decl_822 g ℤ := fun γ => auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : aux_decl_822 g ℤ, aux_sym_7674 (a * b) = aux_sym_7674 a * aux_sym_7674 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (aux_decl_822 g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // AuxNs457 A k γ} => aux_sym_7674 (o γ))
  have aux_sym_10673 : ∀ k m γ, k ≤ m → AuxNs457 A k γ → AuxNs457 A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := finrank_le_of_submodule_lem_19 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, aux_sym_10673 _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have aux_sym_5024 : ∀ a γ, aux_sym_7674 (o (a * γ)) = aux_sym_7674 (auxDef_6169 (σ a)) * aux_sym_7674 (o γ) * aux_sym_7674 (auxDef_6169 (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have aux_sym_3246 : ∀ γ ∈ Submonoid.closure A, aux_sym_7674 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [aux_sym_5024]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (aux_sym_7674 (auxDef_6169 (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (aux_sym_7674 (auxDef_6169 (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, aux_sym_5024 _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, aux_sym_2720, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // AuxNs457 A k γ} => aux_sym_7674 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => aux_sym_10673 _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (aux_sym_2720.symm.le (aux_sym_3246 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end aux_sym_9078.aux_sym_6091
