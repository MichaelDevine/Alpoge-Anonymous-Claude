import Proofs.Matrix.MatrixSubmoduleLinearMap28
import Proofs.Matrix.MatrixDetRingHomEq4
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
import Proofs.IntermediateField.IntermediateFieldPolyMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879 IntermediateField
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 aux_sym_3388 aux_lem_9112 aux_lem_5273)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_decl_11 (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem aux_sym_4059 {N : ℕ} {A B : AuxNs196 g ℤ} : AuxNs1940 N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem aux_eq_lem_5121 {N : ℕ} {A B : AuxNs196 g ℤ} (h : AuxNs1940 N A B) : ∃ K, aux_sym_10136 K ∧ aux_sym_345 A = aux_sym_345 B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := aux_sym_4059.1 h
  exact ⟨aux_sym_7081 K, of_matrix_lem_47 K, by rw [← eq_of_matrix_lem_325]; exact eq_of_matrix_lem_197 _ _⟩
def ringHomComplexDef_22 (σ : ℂ ≃+* ℂ) (τ : aux_sym_3628 g) : Prop := ∃ (τ' : aux_sym_3628 g) (u : _) (γ : aux_sym_5458 g), AuxNs1714 σ τ τ' u ∧ aux_sym_47 γ.1 τ' = τ

theorem aux_sym_369 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (a1 : auxDef_7294) {σ : ℂ ≃+* ℂ} {τ : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (h : AuxNs1714 σ τ τ u) {α : AuxNs196 g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → aux_sym_10136 (α * aux_sym_345 (u N) * α⁻¹)) :
    ringHomComplexDef_22 σ (complexDef_601 α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, aux_sym_6589, -⟩ := a1 M hM dvd_rfl σ _ (aux_eq_lem_16387 aux_sym_1247 hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := aux_sym_6428 l1 aux_sym_1247 g σ τ τ τ' u v α hα h aux_sym_6589
  obtain ⟨w, -, hw⟩ := (iff_of_ring_hom_complex_lem_5.1 aux_sym_6589).2.2.aux_decl_130 (aux_sym_3970 l1 aux_sym_6589.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : aux_sym_10136 δ := by
    obtain ⟨a, a0, aux_sym_3384⟩ := lt_of_matrix_lem_5 δ
    obtain ⟨b, aux_sym_3389, aux_sym_10669⟩ := lt_of_matrix_lem_5 α⁻¹
    have aux_sym_3759 : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ aux_sym_3759 ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, h_step_53987, e1⟩ := aux_eq_lem_5121 (hc _ aux_sym_3759)
    obtain ⟨K', h_step_1500, e2⟩ := aux_eq_lem_5121 (aux_iff_lem_1224.2 (((aux_sym_7793 _).map_mul _ _).trans ((hw _ aux_sym_3759).2.trans (aux_sym_7793 _).map_one.symm)))
    rw [aux_sym_2869, show aux_sym_345 (1 : AuxNs196 g ℤ) = 1 from matrix_eq_lem_14] at e2
    rw [aux_sym_2869, aux_sym_2869, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have aux_sym_2275 : aux_sym_10136 (aux_sym_345 (w (D * (N₀ * (a * b))))) := of_matrix_lem_47 _
    generalize aux_sym_345 (v _) = x, aux_sym_345 (u _) = y, aux_sym_345 (w _) = x' at *
    have aux_sym_7858 : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have aux_sym_755 : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [aux_sym_755, aux_sym_7858]
    exact ((s.add (((aux_sym_3384.mul h_step_53987).mul aux_sym_10669).smul _)).mul aux_sym_2275).aux_sym_60 ((aux_sym_3384.mul h_step_1500).smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (aux_lem_11936 ?_)⟩, aux_sym_6589, ?_⟩
  · rw [aux_lem_29046, aux_lem_29046, aux_eq_lem_6975]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(aux_sym_1247 g).1, ← e]; exact ((((aux_sym_1247 g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

theorem finrank_lem_3 {M : ℕ} {k : AuxStruct297} {τ : aux_sym_3628 g} (h : AuxStruct101 M k τ) : AuxNs823 ⊥ M (Module.finrank ℚ k) τ := by
  have := h.2.1
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun q => bot_le (a := k.toSubfield) q.2
  have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  exact ⟨L, Module.finite_of_finrank_pos (e ▸ Module.finrank_pos), e.ge, h.2.2.2⟩

theorem aux_sym_377 (base : aux_sym_9078.auxDef_369) (aux_sym_8421 : aux_sym_3388) (g : ℕ) : AuxNs1460 fun M => ∃ C : ℕ, ∀ (k : AuxStruct297) (τ : aux_sym_3628 g), FiniteDimensional ℚ k →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ringHomComplexDef_22 σ τ) → ∃ k₁, AuxStruct101 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨M₀, h0, H⟩ := base g 1 one_pos
  refine ⟨M₀, h0, fun M hM d => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM d
  obtain ⟨C, aux_sym_8421⟩ := aux_sym_8421 g M 1 𝒯 b hM
  have aux_sym_2279 : IsIntegral ℚ _ := ((aux_lem_5273 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ f h => ?_⟩
  obtain ⟨k₁, a, b⟩ := aux_sym_8421 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)

theorem den (aux_sym_3490 : aux_sym_1764) (aux_sym_5791 : aux_sym_10759) (aux_sym_5655 : AuxNs5713) (aux_sym_9088 : AuxNs5361) (aux_sym_407 : auxDef_9569) (base : aux_sym_9078.auxDef_369) (aux_sym_8421 : aux_sym_3388) (aux_sym_7631 : aux_sym_9078.aux_sym_7375) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : AuxStruct297) (τ : aux_sym_3628 g) (𝔩 : Lie g), FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ringHomComplexDef_22 σ τ) →
      AuxNs458 𝔩 τ → 𝔩 ≤ aux_sym_9078.aux_decl_364 τ → ∃ N ≤ (Module.finrank ℚ k + 2) ^ c, AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N := by
  obtain ⟨M, hM, H⟩ := aux_lem_9112 (aux_sym_377 base aux_sym_8421 g) (aux_sym_7631 g)
  obtain ⟨⟨C, dg⟩, a, b, aux_sym_3044⟩ := H M hM dvd_rfl
  obtain ⟨e, aux_sym_407⟩ := aux_sym_407 g
  obtain ⟨c, hc⟩ := aux_decl_11 (((Polynomial.C a * (Polynomial.C C * Polynomial.X) ^ b + 2) ^ e + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := aux_sym_3044 _ τ i.1 (finrank_lem_3 i)
  obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_3490 g).2.2.2.2 τ i.1
  have n1 := ((aux_sym_9088 g τ).2.1 _ h1).1
  have aux_sym_6544 := ((aux_sym_9088 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → aux_sym_179 x τ ⊆ aux_sym_179 y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : aux_sym_179 (aux_sym_9078.aux_decl_364 τ) τ = aux_sym_179 𝔥 τ := ((((aux_sym_5791 g _ τ aux_sym_6544).2.2.2.1 _ n1).2 (mono (aux_sym_1112 _ h1.2.2))).2 h2.le)
  obtain ⟨h_step_20775, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := (aux_sym_5655 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (aux_sym_5655 g h_step_20775 τ).2 aux_sym_6212
  obtain ⟨-, aux_sym_1323, aux_sym_1492⟩ := (aux_sym_5655 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := aux_sym_407 𝔥 h_step_20775 τ N n1 aux_sym_6212.1 aux_sym_9003 aux_sym_4882 p1 h3
  obtain ⟨N₂, aux_sym_1252, aux_sym_8663⟩ := aux_sym_407 h_step_20775 𝔩 τ N₁ aux_sym_6212.1 t.1 (aux_sym_1492 _ τ aux_sym_6212.1 (by rw [aux_sym_2337, ← w]; exact mono m))
    ((p2 _ τ aux_sym_6544 (by rw [aux_sym_2337, w])).trans (aux_sym_1112 _ (((aux_sym_3490 g).2.2.1 𝔩 _).2 t.1.2.2))) aux_sym_1323 r2
  refine ⟨N₂, aux_sym_1252.trans (le_trans ?_ (hc _)), aux_sym_8663⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr

end aux_sym_6671.aux_sym_4958
