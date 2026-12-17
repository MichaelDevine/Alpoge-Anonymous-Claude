import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq44
import Proofs.Matrix.MatrixDetSubmoduleEq49

set_option autoImplicit false
noncomputable section
namespace AuxNs893.aux_sym_220
open aux_sym_9078 Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_of_complex_finset_lem {A κ κ' : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (h : F.AuxNs400 X θ 𝒯) (e : κ' ≃ κ) :
    ∃ h_step_53088, F.AuxNs400 X (fun p i => θ p (e i)) h_step_53088 := by
  classical
  refine ⟨𝒯.image (Finset.map e.symm.toEmbedding), fun τ t z => h.ne τ t (funext fun k => by
    simpa using congrFun z (e.symm k)), fun τ t => ?_, fun x x0 ⟨T', t1, t2⟩ hr => ?_⟩
  · obtain ⟨T, a, b⟩ := h.aux_sym_4076 τ t
    exact ⟨_, Finset.mem_image_of_mem _ a, by simpa using b⟩
  · obtain ⟨T, a, rfl⟩ := Finset.mem_image.1 t1
    obtain ⟨τ, t, s, s0, aux_sym_4847⟩ := h.image (x ∘ e.symm) (fun z => x0 (funext fun i => by simpa using congrFun z (e i)))
      ⟨T, a, by simpa using t2⟩ fun k P p1 p2 => by
        rw [← eval_rename]
        refine hr k _ p1.rename_isHomogeneous fun τ t => ?_
        rw [eval_rename]; convert p2 τ t; ext i; simp
    exact ⟨τ, t, s, s0, funext fun i => by simpa using congrFun aux_sym_4847 (e i)⟩
theorem aux_eq_lem_200 {κ : Type} (k : ℕ) : ∀ β : κ →₀ ℕ, β.degree = k → ∃ j : Fin k → κ, β = ∑ l, Finsupp.single (j l) 1 := by
  classical
  induction k with
  | zero => exact fun β h => ⟨Fin.elim0, by rw [(Finsupp.degree_eq_zero_iff β).1 h]; simp⟩
  | succ k ih =>
    intro β h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (fun z => by simp [z] at h : β ≠ 0)
    have e : β = Finsupp.single i 1 + (β - Finsupp.single i 1) :=
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))).symm
    obtain ⟨j, hj⟩ := ih (β - Finsupp.single i 1) (by rw [e, map_add, Finsupp.degree_single] at h; omega)
    exact ⟨Fin.cons i j, by rw [Fin.sum_univ_succ, e, hj]; simp⟩
open aux_sym_2832 in
theorem aux_lem_26175 (aux_sym_8362 : finrankComplexIInfDef) {g r M : ℕ} {𝒯 h_step_53088} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) (aux_sym_5355 : F.AuxNs400 (aux_sym_10858 g r) (co M) h_step_53088) :
    ∃ (D : AuxNs462 g r M ⊥) (e : Fin D.n ≃ aux_sym_3063 g r M), (∀ i, (D.α i).degree = 1) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  let e := (Fintype.equivFin (aux_sym_3063 g r M)).symm
  have s0 : ∀ S ∈ (⊥ : aux_sym_2832.Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  have em : ∀ x : aux_sym_3063 g r M → ℂ, aux_sym_176 (fun i => Finsupp.single (e i) 1) x = fun i => x (e i) := fun x => by
    ext i; simp [aux_sym_176]
  obtain ⟨h_step_4764, m₁⟩ := exists_of_complex_finset_lem aux_sym_5355 e
  refine ⟨⟨_, fun i => Finsupp.single (e i) 1, h_step_4764, s0, by simpa only [em] using m₁, fun T t T' t' => ?_,
    fun π i => ⟨e.symm (Prod.map id π (e i)), by simp⟩, fun i i' => ⟨by simp, fun S h => by
      simp [(Submodule.mem_bot ℚ).1 h]⟩, fun T t s hs => ?_⟩, e, fun i => by simp, fun T i => congrFun (em _) i⟩
  · rw [em, em, (((aux_sym_8362 g r).2.2 T t).2.2.2.2.2 ⊥ s0).2.2.2]
    constructor
    · rintro ⟨s, s0, h⟩
      obtain ⟨γ, a, b⟩ := aux_sym_9404.sep T t T' t' ⟨s, s0, funext fun k => by simpa using congrFun h (e.symm k)⟩
      exact ⟨γ, a, T, ⟨0, zero_mem _, by simp [aux_sym_161]⟩, b⟩
    · rintro ⟨γ, a, _, ⟨S, h, rfl⟩, rfl⟩
      obtain rfl : S = 0 := by simpa [aux_sym_9204] using h
      obtain ⟨s, s0, h⟩ := ((aux_sym_9404.mem γ).1 a).2 T t
      exact ⟨s, s0, funext fun i => by simpa [aux_sym_161] using congrFun h (e i)⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, h₀⟩
    · exact ⟨0, 0, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    refine ⟨0, β₀.degree, by simp, fun β h => ?_⟩
    obtain ⟨j, hj⟩ := aux_eq_lem_200 _ β (hs β h β₀ h₀).1
    exact ⟨fun l => e.symm (j l), by simpa using hj⟩

def aux_decl_315 {g r : ℕ} (i : aux_sym_6975 (g + r)) : ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 2) ((aux_sym_2832.aux_sym_7858 g r).symm i)
open aux_sym_2832 in
theorem aux_eq_lem_3326 {g r : ℕ} (t c : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) (i j : aux_sym_6975 (g + r)) :
    aux_sym_241 c a (v * (t • 1 : AuxNs4330 r ℚ)) ((t • 1 : AuxNs4330 r ℚ)ᵀ * S * (t • 1 : AuxNs4330 r ℚ)) i j = t ^ (aux_decl_315 j - aux_decl_315 i) * aux_sym_241 c a v S i j := by
  obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨j, rfl⟩ := (aux_sym_7858 g r).surjective j
  simp only [aux_sym_241, aux_sym_6390.aux_eq_lem_305, aux_decl_315, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [sq, mul_assoc]
open aux_sym_2832 in
theorem submodule_le_lem_29 (m1 : auxDef_11792) (pu : auxDef_1957) {g r : ℕ} {N ω : ℕ} (aux_sym_3759 : 0 < N) {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, auxDef_2505 A)
    (h : ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : AuxNs196 (g + r) ℤ, B = aux_sym_345 Z ∧ ∀ i j, |Z i j| ≤ ω}) :
    ∀ A ∈ aux_sym_68 ((N : ℚ) • 1 : AuxNs4330 r ℚ) 𝔥, A ∈ Submodule.span ℚ {B | B ∈ aux_sym_68 ((N : ℚ) • 1 : AuxNs4330 r ℚ) 𝔥 ∧
      ∃ Z : AuxNs196 (g + r) ℤ, B = aux_sym_345 Z ∧ ∀ i j, |Z i j| ≤ (N ^ 2 * ω : ℕ)} := by
  intro A hA
  obtain ⟨c, a, v, S, x, rfl⟩ := ((pu g r r _).2 𝔥 hp A).1 hA
  let Φ : AuxNs196 (g + r) ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ :=
    { toFun := fun B => Matrix.of fun i j => (N : ℚ) ^ (aux_decl_315 j - aux_decl_315 i) * B i j
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp [mul_left_comm] }
  have e : ∀ c a v S, aux_sym_241 c a (v * ((N : ℚ) • 1 : AuxNs4330 r ℚ)) (((N : ℚ) • 1 : AuxNs4330 r ℚ)ᵀ * S * ((N : ℚ) • 1 : AuxNs4330 r ℚ)) =
    Φ (aux_sym_241 c a v S) := fun c a v S => Matrix.ext (aux_eq_lem_3326 _ c a v S)
  rw [e]
  refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (h _ x))
  rintro B ⟨b, Z, aux_sym_7014, aux_sym_619⟩
  obtain ⟨c, a, v, S, -, -, y⟩ := (aux_sym_6390.aux_iff_lem_698 m1).1 (hp B b)
  refine Submodule.mem_comap.2 <| Submodule.subset_span ⟨((pu g r r _).2 𝔥 hp _).2 ⟨c, a, v, S, y ▸ b, by rw [e, ← y]⟩,
    Matrix.of fun i j => (N : ℤ) ^ (aux_decl_315 j - aux_decl_315 i) * Z i j, by ext; simp [Φ, aux_sym_7014, aux_sym_345], fun i j => ?_⟩
  have : aux_decl_315 j ≤ 2 := by unfold aux_decl_315; rcases (aux_sym_7858 g r).symm j with _ | _ | _ <;> simp
  rw [of_apply, abs_mul, abs_pow, Nat.abs_cast]
  push_cast
  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast aux_sym_3759) (by omega)) (aux_sym_619 i j) (abs_nonneg _) (by positivity)
end AuxNs893.aux_sym_220
