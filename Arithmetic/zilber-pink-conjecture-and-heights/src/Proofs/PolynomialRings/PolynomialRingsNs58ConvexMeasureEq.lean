import Proofs.CoreArithmetic.OptimalSubvarietiesPolynomialRingsStruct232
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
theorem convex_measure_eq_zero_lem_1000 {f : A → ℂ} (hf : f ∈ F.polynomial_rings_iff_lem_218 θ) {a b : A} (h : ConvexMeasureNs1122 (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  have : eval (θ b) P = s ^ k * eval (θ a) P := by rw [e]; exact PolynomialRingsNs244.artin_galois_le_of_mvpoly_poly_lem_74 hP (RingHom.id ℂ) s (θ a)
  simp [this, hs]
omit [Fintype κ] in
theorem computable_eq_lem_108 {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1
theorem witt_subspace_mem_lem_272 {W : Set A} (h : F.Closed2 X (F.polynomial_rings_iff_lem_218 θ) W) {a b : A} (ha : a ∈ X) (hb : b ∈ X) (p : ConvexMeasureNs1122 (θ a) (θ b)) :
    b ∈ W ↔ a ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  simp only [Set.mem_ofPred_eq, ha, hb, true_and]
  exact forall₂_congr fun f hf => convex_measure_eq_zero_lem_1000 (hT hf) p
omit [Fintype κ] in
theorem combinatorics_graph_eq_lem_5790 (x : κ → ℂ) : ConvexMeasureNs1122 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
omit [Fintype κ] in
theorem core_arithmetic_eq_lem_5108 {𝓕 : Set (A → ℂ)} {W : Set A} (s : W ⊆ X)
    (h : ∀ p ∈ X, p ∉ W → ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0) : F.Closed2 X 𝓕 W :=
  ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, Set.ext fun p => ⟨fun m => ⟨s m, fun _ hf => hf.2 p m⟩, fun m =>
    by_contra fun n => let ⟨f, a, b, c⟩ := h p m.1 n; c (m.2 f ⟨a, b⟩)⟩⟩
omit [Fintype κ] in
theorem polynomial_rings_exists_lem_650 {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.Closed2 X 𝓕 W) {p : A} (hp : p ∈ X) (n : p ∉ W) :
    ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := h
  by_contra c
  exact n ⟨hp, fun f hf => by_contra fun z => c ⟨f, hT hf, fun q hq => hq.2 f hf, z⟩⟩
theorem abs_le_lem_6 (ne : ∀ p ∈ X, θ p ≠ 0) {p : A} (hp : p ∈ X) : F.Closed2 X (F.polynomial_rings_iff_lem_218 θ) {q ∈ X | ConvexMeasureNs1122 (θ p) (θ q)} := by
  refine core_arithmetic_eq_lem_5108 (fun _ h => h.1) fun q hq n => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne p hp)
  have : ∃ j, θ p i * θ q j - θ p j * θ q i ≠ 0 := by
    by_contra c
    push Not at c
    have e : θ q = (θ q i / θ p i) • θ p := funext fun j => by
      have h0 : θ p i ≠ 0 := hi
      rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination c j
    exact n ⟨hq, _, fun z => ne q hq (by rw [e, z, zero_smul]), e⟩
  obtain ⟨j, hj⟩ := this
  refine ⟨_, ⟨1, C (θ p i) * MvPolynomial.X j - C (θ p j) * MvPolynomial.X i,
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun _ => trivial, rfl⟩, ?_, by simpa using hj⟩
  rintro t ⟨-, s, -, e⟩
  simp [e]; ring
theorem abs_mem_lem_338 {a : A → A} (m : ∀ p ∈ X, a p ∈ X) (ζ : κ → ℂ) (π : κ → κ)
    (h : ∀ p ∈ X, ConvexMeasureNs1122 (fun k => ζ k * θ p (π k)) (θ (a p))) {W : Set A} (c : F.Closed2 X (F.polynomial_rings_iff_lem_218 θ) W) :
    F.Closed2 X (F.polynomial_rings_iff_lem_218 θ) {p ∈ X | a p ∈ W} := by
  refine core_arithmetic_eq_lem_5108 (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := polynomial_rings_exists_lem_650 c (m p hp) fun h => n ⟨hp, h⟩
  have e : ∀ q ∈ X, eval (θ (a q)) P = 0 ↔ eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = 0 := by
    intro q hq
    obtain ⟨s, hs, e⟩ := h q hq
    have e1 : eval (θ (a q)) P = s ^ k * eval (fun k => ζ k * θ q (π k)) P := by
      rw [e]; exact PolynomialRingsNs244.artin_galois_le_of_mvpoly_poly_lem_74 hP (RingHom.id ℂ) s _
    have e2 : eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = eval (fun k => ζ k * θ q (π k)) P := by
      rw [eval₂_comp_left, eval, coe_eval₂Hom]
      congr 1
      · ext r; simp
      · funext c; simp
    simp [e1, e2, hs]
  exact ⟨_, ⟨1 * k, _, hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _,
    fun _ => trivial, rfl⟩, fun q hq => (e q hq.1).1 (z _ hq.2), fun h => nz ((e p hp).2 h)⟩
end

section
variable {A A' κ : Type} [Fintype κ] {X : Set A} (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A')
def up (W : Set A) : Set A' := {T ∈ X' | ∃ p ∈ W, ConvexMeasureNs1122 (θ (σ p)) (θ T)}
variable {X' θ σ}
omit [Fintype κ] in
theorem ideal_prime_eq_zero_lem (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.Closed2 X' (F.polynomial_rings_iff_lem_218 θ) W') :
    F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) {p ∈ X | σ p ∈ W'} := by
  refine core_arithmetic_eq_lem_5108 (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := polynomial_rings_exists_lem_650 c (m p hp) fun h => n ⟨hp, h⟩
  exact ⟨_, ⟨k, P, hP, fun _ => trivial, rfl⟩, fun q hq => z _ hq.2, nz⟩
theorem matrix_linear_iff_of_matrix_lem_58 (m : ∀ p ∈ X, σ p ∈ X') {W : Set A} (c : F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) W) {p : A} (hp : p ∈ X) :
    σ p ∈ up X' θ σ W ↔ p ∈ W :=
  ⟨fun ⟨_, _, hq, h⟩ => (witt_subspace_mem_lem_272 c (computable_eq_lem_108 c hq) hp h).2 hq, fun h => ⟨m p hp, p, h, combinatorics_graph_eq_lem_5790 _⟩⟩
theorem abs_mem_lem_6 (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.Closed2 X' (F.polynomial_rings_iff_lem_218 θ) W') (s : W' ⊆ up X' θ σ X) :
    up X' θ σ {p ∈ X | σ p ∈ W'} = W' :=
  Set.ext fun T => ⟨fun ⟨a, p, hp, h⟩ => (witt_subspace_mem_lem_272 c (m p hp.1) a h).2 hp.2, fun h =>
    let ⟨a, p, hp, e⟩ := s h; ⟨a, p, ⟨hp, (witt_subspace_mem_lem_272 c (m p hp) a e).1 h⟩, e⟩⟩
theorem polynomial_rings_prop_lem_1244 (abelianHeightsDef_244 : F.Closed2 X' (F.polynomial_rings_iff_lem_218 θ) (up X' θ σ X)) {W : Set A}
    (c : F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) W) : F.Closed2 X' (F.polynomial_rings_iff_lem_218 θ) (up X' θ σ W) := by
  refine core_arithmetic_eq_lem_5108 (fun _ h => h.1) fun T hT n => ?_
  by_cases h : T ∈ up X' θ σ X
  · obtain ⟨-, p, hp, e⟩ := h
    obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := polynomial_rings_exists_lem_650 c hp fun h => n ⟨hT, p, h, e⟩
    have m : (fun T => eval (θ T) P) ∈ F.polynomial_rings_iff_lem_218 θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
    exact ⟨_, m, fun _ ⟨_, q, hq, e⟩ => (convex_measure_eq_zero_lem_1000 m e).2 (z q hq), fun h => nz ((convex_measure_eq_zero_lem_1000 m e).1 h)⟩
  · obtain ⟨f, hf, z, nz⟩ := polynomial_rings_exists_lem_650 abelianHeightsDef_244 hT h
    exact ⟨f, hf, fun q ⟨a, p, hp, e⟩ => z q ⟨a, p, computable_eq_lem_108 c hp, e⟩, nz⟩

theorem fin (n1 : F.WittSubspaceWeightNs10) (polynomial_rings_not_lem_24 : F.ArtinGaloisNs32) (linear_recurrence_eq_lem_320 : F.PolynomialRingsNs1298) (artin_galois_le_lem_2710 : F.AbsStruct64) (tr : AbsStruct106) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {h_step_hyp_12926 : Set A' → Prop} {h_step_hyp_17290 : Set (A → ℂ)} {h_step_hyp_38930 : Set A → Prop} {R : A → A → Prop} {N : ℕ}
    (no : F.ArtinGaloisStruct628 X' (F.polynomial_rings_iff_lem_218 θ)) (matrix_linear_le_lem_1054 : F.IsAbsExistsPred300 X' (F.polynomial_rings_iff_lem_218 θ) h_step_hyp_12926) (op : F.IsAbsEqPred30 X' (F.polynomial_rings_iff_lem_218 θ) h_step_hyp_12926)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : h_step_hyp_12926 (up X' θ σ X))
    (detDef_12 : F.dim X' (F.polynomial_rings_iff_lem_218 θ) (up X' θ σ X) = N)
    (ac : ∀ p ∈ X, a 1 p = p ∧ ∀ γ ∈ Γ, a γ p ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) p = a δ (a γ p))
    (hR : ∀ p ∈ X, ∀ q, R p q ↔ ∃ γ ∈ Γ, q = a γ p)
    (mv : ∀ γ ∈ Γ, ∀ W, F.Closed2 X' (F.polynomial_rings_iff_lem_218 θ) W → F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) {p ∈ X | σ (a γ p) ∈ W})
    (artin_galois_mem_lem_526 : ∃ G₀ : Set G, G₀.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G₀, γ' ∈ Γ ∧ ∀ p ∈ X, ConvexMeasureNs1122 (θ (σ p)) (θ (σ (a (γ'⁻¹ * γ) p))))
    (sep : ∀ p ∈ X, ∀ q ∈ X, ConvexMeasureNs1122 (θ (σ p)) (θ (σ q)) → ∃ γ ∈ Γ, q = a γ p)
    (f1 : ∀ f ∈ h_step_hyp_17290, F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) {p ∈ X | f p = 0} ∧
      ∀ γ ∈ Γ, ∀ p ∈ X, f p = 0 → f (a γ p) = 0)
    (f2 : ∀ h ∈ F.polynomial_rings_iff_lem_218 θ, ∃ f ∈ h_step_hyp_17290, ∀ p ∈ X, f p = 0 ↔ ∃ γ ∈ Γ, h (σ (a γ p)) = 0)
    (𝒟 : Set (Set A)) (dX : ∀ D ∈ 𝒟, D ⊆ X ∧ ∀ γ ∈ Γ, a γ '' D ∈ 𝒟)
    (s0 : ∀ S, h_step_hyp_38930 S ↔ ∃ D ∈ 𝒟, S = IsAbsExistsPred14 R D)
    (s1 : ∀ S' ⊆ up X' θ σ X, h_step_hyp_12926 S' ↔ ∃ D ∈ 𝒟, S' = up X' θ σ D) :
    ZilberPinkHolds X h_step_hyp_17290 h_step_hyp_38930 R N := by
  classical
  have nm : ∀ γ ∈ Γ, ∀ p ∈ X, ∀ q ∈ X, ConvexMeasureNs1122 (θ (σ p)) (θ (σ q)) → ConvexMeasureNs1122 (θ (σ (a γ p))) (θ (σ (a γ q))) :=
    fun γ hγ p hp q hq e => by
      have u := m _ ((ac p hp).2 γ hγ).1
      exact ((witt_subspace_mem_lem_272 (mv γ hγ _ (abs_le_lem_6 ne u)) hp hq e).2 ⟨hp, u, combinatorics_graph_eq_lem_5790 _⟩).2.2
  have abelianHeightsDef_244 := (matrix_linear_le_lem_1054.1 _ sY).1
  have mvpoly_poly_coeff_le_lem_128 : ∀ 𝓕 : Set (A → ℂ), F.Closed2 X 𝓕 X := fun _ => ⟨∅, by simp, by simp⟩
  have core_arithmetic_le_lem_1128 : ∀ W, F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) W → {p ∈ X | σ p ∈ up X' θ σ W} = W := fun W c =>
    Set.ext fun p => ⟨fun h => (matrix_linear_iff_of_matrix_lem_58 m c h.1).1 h.2, fun h => ⟨computable_eq_lem_108 c h, (matrix_linear_iff_of_matrix_lem_58 m c (computable_eq_lem_108 c h)).2 h⟩⟩
  have matrix_linear_le_lem_562 : ∀ W ⊆ X, up X' θ σ W ⊆ up X' θ σ X := fun W s T ⟨a, p, hp, e⟩ => ⟨a, p, s hp, e⟩
  obtain ⟨h_step_hyp_39510, h_step_hyp_8854, h_step_hyp_6842, op₁⟩ := tr A A' X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p))
    (fun S => F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) S ∧ h_step_hyp_12926 (up X' θ σ S)) X' _ h_step_hyp_12926 (up X' θ σ) no matrix_linear_le_lem_1054 ⟨mvpoly_poly_coeff_le_lem_128 _, sY⟩
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨polynomial_rings_prop_lem_1244 abelianHeightsDef_244 c, matrix_linear_le_lem_562 W (computable_eq_lem_108 c)⟩, fun W c W₁ c₁ e => by rw [← core_arithmetic_le_lem_1128 W c, e, core_arithmetic_le_lem_1128 W₁ c₁],
      fun W' c => ⟨_, ideal_prime_eq_zero_lem m c.1, abs_mem_lem_6 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := ideal_prime_eq_zero_lem m (no.union _ _ (polynomial_rings_prop_lem_1244 abelianHeightsDef_244 c) (polynomial_rings_prop_lem_1244 abelianHeightsDef_244 c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [core_arithmetic_le_lem_1128 W c, core_arithmetic_le_lem_1128 W₁ c₁] at this)
    (by simpa using ideal_prime_eq_zero_lem m no.empty) (fun _ => Iff.rfl)
  have core_arithmetic_iff_lem_206 : ∀ γ ∈ Γ, ∀ p ∈ X, a γ⁻¹ (a γ p) = p ∧ a γ (a γ⁻¹ p) = p := fun γ hγ p hp =>
    ⟨by rw [← ((ac p hp).2 γ hγ).2 _ (Γ.inv_mem hγ), inv_mul_cancel, (ac p hp).1],
      by rw [← ((ac p hp).2 _ (Γ.inv_mem hγ)).2 _ hγ, mul_inv_cancel, (ac p hp).1]⟩
  have am : ∀ γ ∈ Γ, ∀ p ∈ X, a γ p ∈ X := fun γ hγ p hp => ((ac p hp).2 γ hγ).1
  have hs : ∀ W ⊆ X, IsAbsExistsPred14 R W = F.IsAbsExistsPred10 a Γ W := fun W s => Set.ext fun q =>
    ⟨fun ⟨p, hp, h⟩ => let ⟨γ, x, y⟩ := (hR p (s hp) q).1 h; ⟨γ, x, p, hp, y⟩,
      fun ⟨γ, x, p, hp, y⟩ => ⟨p, hp, (hR p (s hp) q).2 ⟨γ, x, y⟩⟩⟩
  have matrixLinearDef_1370 : ∀ W ⊆ X, W ⊆ F.IsAbsExistsPred10 a Γ W := fun W s p hp => ⟨1, Γ.one_mem, p, hp, (ac p (s hp)).1.symm⟩
  obtain ⟨G₀, mvpolyPolyAbsDef_50, artin_galois_mem_lem_526⟩ := artin_galois_mem_lem_526
  have IsMatrixLinearExistsPred212 : ∀ W, F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧
      ∀ γ ∈ Γ, F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) (a γ '' W) := fun W c => by
    refine ⟨(mvpolyPolyAbsDef_50.image fun γ => a γ '' W).subset ?_, fun γ hγ => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨γ', x, y, z⟩ := artin_galois_mem_lem_526 γ hγ
      have he := Γ.mul_mem (Γ.inv_mem y) hγ
      have k : ∀ p ∈ X, a γ' (a (γ'⁻¹ * γ) p) = a γ p := fun p hp => by
        rw [← ((ac p hp).2 _ he).2 _ y, mul_inv_cancel_left]
      refine ⟨γ', x, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have u := am _ (Γ.inv_mem he) p (computable_eq_lem_108 c hp)
        have v := (core_arithmetic_iff_lem_206 _ he p (computable_eq_lem_108 c hp)).2
        exact ⟨_, (witt_subspace_mem_lem_272 c u (am _ he _ u) (z _ u)).1 (by rwa [v]), by rw [← k _ u, v]⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, (witt_subspace_mem_lem_272 c (computable_eq_lem_108 c hp) (am _ he _ (computable_eq_lem_108 c hp)) (z _ (computable_eq_lem_108 c hp))).2 hp, k p (computable_eq_lem_108 c hp)⟩
    · convert mv _ (Γ.inv_mem hγ) _ (polynomial_rings_prop_lem_1244 abelianHeightsDef_244 c) using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨am γ hγ q (computable_eq_lem_108 c hq), by rw [(core_arithmetic_iff_lem_206 γ hγ q (computable_eq_lem_108 c hq)).1]; exact (matrix_linear_iff_of_matrix_lem_58 m c (computable_eq_lem_108 c hq)).2 hq⟩
      · exact fun h => ⟨_, (matrix_linear_iff_of_matrix_lem_58 m c (am _ (Γ.inv_mem hγ) p h.1)).1 h.2, (core_arithmetic_iff_lem_206 γ hγ p h.1).2⟩
  have artin_galois_iff_lem_538 : ∀ W, F.Closed2 X h_step_hyp_17290 W ↔ F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) W ∧ F.IsAbsExistsPred10 a Γ W = W := fun W => by
    constructor
    · intro c
      refine ⟨core_arithmetic_eq_lem_5108 (computable_eq_lem_108 c) fun p hp n => ?_, Set.Subset.antisymm ?_ (matrixLinearDef_1370 W (computable_eq_lem_108 c))⟩
      · obtain ⟨f, hf, z, nz⟩ := polynomial_rings_exists_lem_650 c hp n
        obtain ⟨h, x, y, w⟩ := polynomial_rings_exists_lem_650 (f1 f hf).1 hp fun h => nz h.2
        exact ⟨h, x, fun q hq => y q ⟨computable_eq_lem_108 c hq, z q hq⟩, w⟩
      · obtain ⟨T, hT, rfl⟩ := c
        rintro _ ⟨γ, hγ, p, hp, rfl⟩
        exact ⟨am γ hγ p hp.1, fun f hf => (f1 f (hT hf)).2 γ hγ p hp.1 (hp.2 f hf)⟩
    · rintro ⟨c, st⟩
      refine core_arithmetic_eq_lem_5108 (computable_eq_lem_108 c) fun p hp n => ?_
      obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ((linear_recurrence_eq_lem_320 A κ X _).1 W c).2.2
        (((mvpolyPolyAbsDef_50.inter_of_left Γ).image fun γ => a γ⁻¹ p).toFinset) (by
          simp only [Set.Finite.mem_toFinset]
          rintro _ ⟨γ, hγ, rfl⟩
          exact ⟨am _ (Γ.inv_mem hγ.2) p hp, fun h => n (st.subset ⟨γ, hγ.2, _, h, (core_arithmetic_iff_lem_206 γ hγ.2 p hp).2.symm⟩)⟩)
      have mm : (fun T => eval (θ T) P) ∈ F.polynomial_rings_iff_lem_218 θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
      obtain ⟨f, hf, e⟩ := f2 _ mm
      refine ⟨f, hf, fun q hq => (e q (computable_eq_lem_108 c hq)).2 ⟨1, Γ.one_mem, by rw [(ac q (computable_eq_lem_108 c hq)).1]; exact z q hq⟩,
        fun h => ?_⟩
      obtain ⟨γ, hγ, h⟩ := (e p hp).1 h
      obtain ⟨γ', x, y, w⟩ := artin_galois_mem_lem_526 _ (Γ.inv_mem hγ)
      have := (convex_measure_eq_zero_lem_1000 mm (w _ (am γ hγ p hp))).2 h
      rw [← ((ac p hp).2 γ hγ).2 _ (Γ.mul_mem (Γ.inv_mem y) (Γ.inv_mem hγ)), inv_mul_cancel_right] at this
      exact nz _ ((Set.Finite.mem_toFinset _).2 ⟨γ', ⟨x, y⟩, rfl⟩) this
  have polynomialRingsDef_692 : ∀ D ⊆ X, F.IsAbsExistsPred10 a Γ {p ∈ X | σ p ∈ up X' θ σ D} = F.IsAbsExistsPred10 a Γ D := fun D s => by
    refine Set.Subset.antisymm ?_ fun q ⟨γ, x, p, hp, e⟩ => ⟨γ, x, p, ⟨s hp, m p (s hp), p, hp, combinatorics_graph_eq_lem_5790 _⟩, e⟩
    rintro _ ⟨γ, hγ, q, ⟨hq, -, p, hp, e⟩, rfl⟩
    obtain ⟨δ, hδ, rfl⟩ := sep p (s hp) q hq e
    exact ⟨γ * δ, Γ.mul_mem hγ hδ, p, hp, (((ac p (s hp)).2 δ hδ).2 γ hγ).symm⟩
  obtain ⟨h_step_hyp_49548, -, h_step_hyp_8852, h_step_hyp_25210, h_step_hyp_21672⟩ := artin_galois_le_lem_2710 A G a Γ X _ h_step_hyp_17290
    (fun S => F.Closed2 X (F.polynomial_rings_iff_lem_218 fun p => θ (σ p)) S ∧ h_step_hyp_12926 (up X' θ σ S)) h_step_hyp_38930 h_step_hyp_39510 ac IsMatrixLinearExistsPred212 artin_galois_iff_lem_538
    (fun S ⟨c, s⟩ γ hγ => by
      obtain ⟨D, hD, e⟩ := (s1 _ (matrix_linear_le_lem_562 S (computable_eq_lem_108 c))).1 s
      have c' := (IsMatrixLinearExistsPred212 S c).2 γ hγ
      refine ⟨c', (s1 _ (matrix_linear_le_lem_562 _ (computable_eq_lem_108 c'))).2 ⟨_, (dX D hD).2 γ hγ, Set.Subset.antisymm ?_ ?_⟩⟩
      · rintro T ⟨x, _, ⟨q, hq, rfl⟩, t, ht, y⟩
        obtain ⟨-, p, hp, z⟩ := e.subset ((matrix_linear_iff_of_matrix_lem_58 m c (computable_eq_lem_108 c hq)).2 hq)
        obtain ⟨u, hu, w⟩ := nm γ hγ p ((dX D hD).1 hp) q (computable_eq_lem_108 c hq) z
        exact ⟨x, _, ⟨p, hp, rfl⟩, t * u, mul_ne_zero ht hu, by rw [y, w, mul_smul]⟩
      · rintro T ⟨x, _, ⟨p, hp, rfl⟩, y⟩
        have u := (dX D hD).1 hp
        exact ⟨x, _, ⟨p, (matrix_linear_iff_of_matrix_lem_58 m c u).1 (e.symm.subset ⟨m p u, p, hp, combinatorics_graph_eq_lem_5790 _⟩), rfl⟩, y⟩)
    (fun S' => (s0 S').trans ⟨fun ⟨D, hD, e⟩ => by
        have s := (s1 _ (matrix_linear_le_lem_562 D (dX D hD).1)).2 ⟨D, hD, rfl⟩
        refine ⟨_, ⟨ideal_prime_eq_zero_lem m (matrix_linear_le_lem_1054.1 _ s).1, by rwa [abs_mem_lem_6 m (matrix_linear_le_lem_1054.1 _ s).1 (matrix_linear_le_lem_562 D (dX D hD).1)]⟩, ?_⟩
        rw [e, hs D (dX D hD).1, polynomialRingsDef_692 D (dX D hD).1],
      fun ⟨S, ⟨c, s⟩, e⟩ => by
        obtain ⟨D, hD, e'⟩ := (s1 _ (matrix_linear_le_lem_562 S (computable_eq_lem_108 c))).1 s
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← polynomialRingsDef_692 D (dX D hD).1, ← e', core_arithmetic_le_lem_1128 S c]⟩⟩) h_step_hyp_8854
  have h_eq_hyp_7248 := h_step_hyp_21672 (op₁ fun V h _ => op V h)
  refine ⟨⟨fun p hp => ?_, fun W c => (hs W (computable_eq_lem_108 c)).trans ((artin_galois_iff_lem_538 W).1 c).2, h_step_hyp_25210.1, ?_, h_step_hyp_25210.2⟩, h_eq_hyp_7248,
    polynomial_rings_not_lem_24 A X h_step_hyp_17290 h_step_hyp_38930 h_step_hyp_49548 h_step_hyp_25210 h_eq_hyp_7248⟩
  · have sp := Set.singleton_subset_iff.2 hp
    rw [hs _ sp]
    have c := abs_le_lem_6 (θ := fun p => θ (σ p)) (fun q h => ne _ (m q h)) hp
    refine ⟨(artin_galois_iff_lem_538 _).2 ⟨?_, Set.Subset.antisymm ?_ (matrixLinearDef_1370 _ ?_)⟩, ⟨p, matrixLinearDef_1370 _ sp rfl⟩, fun Y Z ideal_norm_ideal_iff_lem submoduleDef_248 h => ?_⟩
    · convert ((n1 A X _ h_step_hyp_39510).2.2.1 _ (IsMatrixLinearExistsPred212 _ c).1 (by rintro _ ⟨γ, x, rfl⟩; exact (IsMatrixLinearExistsPred212 _ c).2 γ x)).1 using 1
      rw [← polynomialRingsDef_692 _ sp]
      ext q
      constructor
      · rintro ⟨γ, x, t, ⟨y, -, _, rfl, z⟩, e⟩
        exact ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e.symm⟩
      · rintro ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e⟩
        exact ⟨γ, x, t, ⟨y, m t y, p, rfl, z⟩, e.symm⟩
    · rintro _ ⟨γ, x, _, ⟨δ, y, _, rfl, rfl⟩, rfl⟩
      exact ⟨γ * δ, Γ.mul_mem x y, _, rfl, (((ac _ hp).2 δ y).2 γ x).symm⟩
    · rintro _ ⟨γ, x, _, rfl, rfl⟩; exact am γ x _ hp
    · have k : ∀ Y, F.Closed2 X h_step_hyp_17290 Y → p ∈ Y → F.IsAbsExistsPred10 a Γ {p} ⊆ Y := fun Y c h q ⟨γ, x, t, y, e⟩ =>
        ((artin_galois_iff_lem_538 Y).1 c).2.subset ⟨γ, x, t, y ▸ h, e⟩
      exact (h (matrixLinearDef_1370 _ sp rfl)).imp (k Y ideal_norm_ideal_iff_lem) (k Z submoduleDef_248)
  · have := ((n1 A' X' _ no).2.2.2.2 _ (matrix_linear_le_lem_1054.1 _ sY)).1
    rw [detDef_12, ← h_step_hyp_6842, ← h_step_hyp_8852] at this
    exact this
end

end OptimalSubvarieties.PolynomialRingsNs58
