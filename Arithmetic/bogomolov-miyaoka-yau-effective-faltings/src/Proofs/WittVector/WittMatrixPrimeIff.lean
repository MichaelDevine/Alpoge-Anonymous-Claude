import Proofs.General.AuxLemmas933

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 zmodDef_125)

private theorem matrix_iff_of_prime_lem {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (AuxNs265 p)) (c : σ → AuxNs265 p) (hc : ∀ α, IsUnit (c α)) :
    AuxNs564 (Matrix.of fun α l => c α * w α l) ↔ AuxNs564 w := by
  let v : σ → (aux_sym_1256.aux_sym_7932 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold AuxNs564
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold AuxNs564
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem aux_iff_lem_1503 (w : σ → 𝒜 → A.AuxStruct4) (u : σ → A.AuxStruct4)
    (hu : ∀ α, IsUnit (P.2 (u α))) : AuxNs6901 P (auxDef_2502 u w) ↔ AuxNs6901 P w := by
  have h := matrix_iff_of_prime_lem (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [AuxNs6901, auxDef_2502, map_mul] using h

omit [DecidableEq σ] in
private theorem iff_of_nnreal_lem_8 (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (u : σ → A.AuxStruct4)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.AuxNs4076 P Z (auxDef_2502 u w) a y e p ↔ S.AuxNs4076 P Z w a y e p := by
  have aux_sym_2202 : AuxNs6901 P w → ∀ E : aux_sym_7357 A n P 𝒜, zmodDef_125 ((P.1 : ℕ) ^ n) Z E p →
      S.aux_sym_283 (auxDef_2502 u w) a P E = S.aux_sym_283 w a P E := by
    intro hw E hE
    have h := (S.cont P hP).aux_sym_5969.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [AuxNs218.aux_sym_283, auxDef_2502, map_mul] using h
  rw [AuxNs218.AuxNs4076, AuxNs218.AuxNs4076, aux_iff_lem_1503 P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← aux_sym_2202 hw E hE]
    exact h E hE
  · rw [aux_sym_2202 hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem coeff_eq_lem_160 (w : σ → 𝒜 → A.AuxStruct4) (c : A.AuxStruct4) (α γ β : σ) (l : 𝒜) :
    (P.2 (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [auxDef_653, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem aux_lem_29548 [Finite σ] (w : σ → 𝒜 → A.AuxStruct4) (c : A.AuxStruct4) {α γ : σ} (hαγ : α ≠ γ)
    (hw : AuxNs6901 P w) : AuxNs6901 P (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [AuxNs6901, AuxNs564, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, coeff_eq_lem_160,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem of_nnreal_lem_133 (hPK : AuxNs2398) (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.AuxNs4076 P Z w a y e p) :
    S.AuxNs4076 P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem of_nnreal_lem_174 (hPK : AuxNs2398) (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.AuxStruct4) {α γ : σ} (hαγ : α ≠ γ)
    (h_step_21305 : ∀ l, aux_sym_5807 (fun j => a (α, j)) l ≤ aux_sym_5807 (fun j => a (γ, j)) l)
    (h : S.AuxNs4076 P Z w a y e p) :
    S.AuxNs4076 P Z (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨aux_lem_29548 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).aux_sym_4519 _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr h_step_21305]
  exact h E hE

theorem aux_lem_13311 : auxDef_3286 := by
  intro hPK h_step_11714 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => iff_of_nnreal_lem_8 S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ h_step_39214 hM h_step_19339 h
  have h_step_34140 : IsUnit ((N : AuxNs265 P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact h_step_19339
  have hN : IsUnit (P.2 (-(N : A.AuxStruct4))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left h_step_34140).neg
  have aux_sym_6589 : IsUnit (P.2 (v : A.AuxStruct4)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right h_step_34140
  have h_step_21305 : ∀ l, aux_sym_5807 (fun j => aux_sym_3699 (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      aux_sym_5807 (fun j => aux_sym_3699 (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (h_step_11714 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 h_step_39214) h2
    · exact zero_le
    · exact le_rfl
  have h2 := of_nnreal_lem_133 S P hPK hP Z _ _ y e p α γ h
  have h3 := (iff_of_nnreal_lem_8 S P hP Z _ (Function.update 1 α (-(N : A.AuxStruct4)))
    (aux_sym_3699 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := of_nnreal_lem_174 S P hPK hP Z _ _ y e p 1 hαγ h_step_21305 h3
  have h5 := (iff_of_nnreal_lem_8 S P hP Z _ (Function.update 1 γ (v : A.AuxStruct4))
    (aux_sym_3699 (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using aux_sym_6589
      · simp [hβ]).2 h4
  convert h5 using 2
  have h_step_27436 : ((M : ℤ) : A.AuxStruct4) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [auxDef_653, auxDef_2502, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases h_step_12523 : β = γ
    · subst h_step_12523
      simp [hαγ, hβα, Equiv.swap_apply_right, h_step_27436]
      ring
    · simp [hβα, h_step_12523, Ne.symm hβα, Ne.symm h_step_12523, Equiv.swap_apply_of_ne_of_ne hβα h_step_12523]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
