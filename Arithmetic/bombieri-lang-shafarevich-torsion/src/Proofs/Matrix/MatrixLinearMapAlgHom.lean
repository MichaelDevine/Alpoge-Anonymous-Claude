module
public import Proofs.Prime.RingHomAlgHomSubfieldLe

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open scoped NNReal ENNReal
open Filter

variable [Algebra aux_sym_7787 ℂ] {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

public theorem AuxNs3850.add (h : AuxNs3850) (hM : 0 < M) (he : Even M) (hτ : AuxNs1904 τ) {σ : ℂ ≃ₐ[aux_sym_7787] ℂ}
    {z w z' w' : Fin g → ℂ} (a : AuxNs3684 τ M σ z w) (b : AuxNs3684 τ M σ z' w') : AuxNs3684 τ M σ (z + z') (w + w') := by
  let T : (Fin 2 → Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ :=
    ⟨⟨fun y => y 0 + y 1, fun _ _ => add_add_add_comm _ _ _ _⟩, fun c y => (smul_add c (y 0) (y 1)).symm⟩
  have e : ∀ y, T y = y 0 + y 1 := fun _ => rfl
  have := h g M hM τ he hτ g M τ (Fin 2) T hM he hτ (fun y hy => by
    obtain ⟨n, hn⟩ := hy 0
    obtain ⟨n', hn'⟩ := hy 1
    refine ⟨n + n', ?_⟩
    rw [e, hn, hn', aux_sym_5201, aux_sym_5201, aux_sym_5201, ← Matrix.mulVec_add]
    exact congrArg _ (funext fun j => by simp [mul_add])) σ ![z, z'] ![w, w'] (by simpa using ⟨a, b⟩)
  simpa [e] using this

public theorem AuxNs5336.of_alg_hom_complex_lem_5 (h : AuxNs5336) (hM : 0 < M) (he : Even M) (hτ : AuxNs1904 τ)
    (σ : ℂ ≃ₐ[aux_sym_7787] ℂ) (q : Fin g ⊕ Fin g → ℚ) : AuxNs3684 τ M σ (aux_sym_5201 τ q) (aux_sym_5201 τ q) := by
  obtain ⟨y, κ, e⟩ := hτ.2 M q hM
  have aux_sym_6518 : κ ≠ 0 := fun z => (h g M hM τ he hτ).1 _ (by rw [e, z, zero_smul])
  refine ⟨σ κ * κ⁻¹, funext fun c => ?_⟩
  rw [e, smul_smul, inv_mul_cancel_right₀ aux_sym_6518]
  exact (map_mul σ _ _).trans (congrArg _ (σ.commutes _))

omit [Algebra aux_sym_7787 ℂ] in
public theorem aux_lem_31973 : auxDef_1827 := by
  intro hG hP hL hN hV _ g M hM τ he hτ E _ _ x hx q
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have sh := tendsto_residual_of_isOpenMap (continuous_add_const fun _ : Unit => aux_sym_5201 τ q) (isOpenMap_add_right _)
  obtain ⟨z, ⟨a, ha, -⟩, b, hb, -⟩ := (dense_of_mem_residual ((gen Unit).and (sh.eventually (gen Unit)))).nonempty
  replace ha := ha ()
  replace hb : AuxNs1041 τ x (z () + aux_sym_5201 τ q) (b ()) := hb ()
  have neg : aux_sym_5201 τ q + aux_sym_5201 τ (-q) = 0 := by
    rw [aux_sym_5201, aux_sym_5201, ← Matrix.mulVec_add]
    exact (congrArg _ (funext fun j => by simp)).trans (Matrix.mulVec_zero _)
  obtain ⟨t, ht⟩ := alg_hom_eq_lem_23 (a ()) (b ()) fun y => ((V _ _ ha).2.2.2 _).2 fun σ m =>
    ((V _ _ hb).2.2.2 _).1 ⟨y, rfl⟩ σ (hL.add hM he hτ m (hP.of_alg_hom_complex_lem_5 hM he hτ σ q))
  refine ⟨AlgEquiv.ofBijective t ⟨t.injective, fun y => ?_⟩, fun w ev hw => ?_⟩
  · obtain ⟨y', e⟩ := ((V _ _ hb).2.2.2 (a () y)).2 fun σ m => ((V _ _ ha).2.2.2 _).1 ⟨y, rfl⟩ σ (by
      simpa only [add_assoc, neg, add_zero] using hL.add hM he hτ m (hP.of_alg_hom_complex_lem_5 hM he hτ σ (-q)))
    exact ⟨y', (a ()).injective ((ht y').trans e)⟩
  · obtain ⟨σ, hσ⟩ := (hG E (a ())).2 ev
    obtain rfl : (σ : ℂ →ₐ[aux_sym_7787] ℂ).comp (a ()) = ev := AlgHom.ext hσ
    convert ((V _ _ hb).2.1 σ _).1 (hL.add hM he hτ (((V _ _ ha).2.1 σ w).2 hw) (hP.of_alg_hom_complex_lem_5 hM he hτ σ q)) using 1
    exact AlgHom.ext fun y => congrArg σ (ht y)

end aux_sym_5167.aux_sym_6953.Dual
