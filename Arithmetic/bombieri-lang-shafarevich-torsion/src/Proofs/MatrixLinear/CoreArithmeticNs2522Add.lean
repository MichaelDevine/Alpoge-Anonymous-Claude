import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart22
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart13
import Proofs.ArtinGalois.CoreArithmeticNs2522LogHeightFinrank

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : CombinatoricsGraphNs30 g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace CombinatoricsGraphNs30

private theorem CoreArithmeticNs218.add (h : X.CoreArithmeticNs218 F) (h' : X.CoreArithmeticNs218 G) : X.CoreArithmeticNs218 (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [CoreArithmeticNs1168.K.mvpoly_poly_eq_lem_4, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

private theorem MatrixLinearNs944.add (h : X.MatrixLinearNs944 σ F F') (h' : X.MatrixLinearNs944 σ G G') :
    X.MatrixLinearNs944 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

private theorem MatrixLinearNs944.smul (h : X.MatrixLinearNs944 σ F F') (c : ℂ) :
    X.MatrixLinearNs944 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

private theorem MatrixLinearNs944.symm (h : X.MatrixLinearNs944 σ F F') : X.MatrixLinearNs944 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

private theorem CoreArithmeticNs218.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.CoreArithmeticNs218 F) (h' : X.CoreArithmeticNs218 G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := matrix_linear_eq_zero_lem_1394 (h.add (h'.smul (-1))).matrix_linear_iff_lem_10 M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

private theorem MatrixLinearNs944.convex_measure_mem_lem_14 (h : X.MatrixLinearNs944 σ F F') (h' : X.MatrixLinearNs944 σ F F'')
    (t : X.CoreArithmeticNs218 F') (t' : X.CoreArithmeticNs218 F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := supp_exists_of_mvpoly_poly_lem_22 σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def submoduleDef_188 : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | X.CoreArithmeticNs218 F ∧ ∀ σ : Γ, ∃ F', X.CoreArithmeticNs218 F' ∧ X.MatrixLinearNs944 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.CoreArithmeticNs218 0 := ⟨by simpa using X.absDef_314.artin_galois_prop_lem_1672.smul 0, fun l _ => funext fun a => by simp [mvpoly_poly_eq_lem_4]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

theorem matrix_linear_prop_lem_1874 (σ : Γ) (w : X.submoduleDef_188) :
    ∃ w' : X.submoduleDef_188, X.MatrixLinearNs944 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem matrix_linear_eq_lem_12966 : ∃ a : Γ → X.submoduleDef_188 →+ X.submoduleDef_188, (∀ σ w, X.MatrixLinearNs944 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using matrix_linear_prop_lem_1874 (X := X)
  have u : ∀ σ (w w' : X.submoduleDef_188), X.MatrixLinearNs944 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).convex_measure_mem_lem_14 h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

private theorem MatrixLinearNs2268.artin_galois_eq_lem_36 (M₀ : M ≠ 0) (h : X.MatrixLinearNs2268 M B F) (e : X.MatrixLinearNs944 σ F F') :
    X.MatrixLinearNs2268 M B F' where
  core_arithmetic_prop_lem_1492 n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := supp_exists_of_mvpoly_poly_lem_22 σ n₀ hx
    rw [e' _ _ e]
    exact (h.core_arithmetic_prop_lem_1492 n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := supp_exists_of_mvpoly_poly_lem_22 σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end CombinatoricsGraphNs30

theorem CombinatoricsGraphNs30.matrix_linear_prop_lem_998 (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.CombinatoricsGraphNs2 M B ω) {c : ℂ} (c₀ : c ≠ 0)
    (low : ∀ b, X.MatrixLinearNs2268 M B (c • X.matrix_linear_prop_lem_16 b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 → σ.1 (c * X.matrix_linear_prop_lem_16 b x) = c * X.matrix_linear_prop_lem_16 b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → V (Fin g) → ℂ, X.SchemesCurvesNs554 ψ ∧
      ∀ i, X.MatrixLinearNs2268 M (abelianHeightsDef_662 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := SubmoduleSumNcardStruct h.orbit
  obtain ⟨a, ha, mul, lin⟩ := matrix_linear_eq_lem_12966 (X := X)
  let w : MatrixLinearNs1568 (Fin g) (16 * k) → X.submoduleDef_188 := fun b =>
    c • ⟨X.matrix_linear_prop_lem_16 b, core_arithmetic_eq_lem_11064 b, fun σ => core_arithmetic_exists_lem_1184 σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).core_arithmetic_eq_lem_7988 M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : MatrixLinearNs1568 (Fin g) (16 * k) × Fin r → X.submoduleDef_188 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (MatrixLinearNs1568 (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.MatrixLinearNs2268 M B (a (s j) (w b)).1 := fun b j => (low b).artin_galois_eq_lem_36 M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.submoduleDef_188.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.matrix_linear_prop_lem_16 b = c⁻¹ • X.submoduleDef_188.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).polynomial_rings_eq_lem_8.pow _).mul ((lw _ j).core_arithmetic_prop_lem_1492 n x n₀ hx)
  · beta_reduce
    rw [val]
    exact ArtinGaloisNs2078.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end CoreArithmeticNs2522
