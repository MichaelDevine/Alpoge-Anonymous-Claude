import Proofs.Matrix.MatrixFinrankSubmoduleEq16

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.Top.U
open Matrix Complex aux_sym_6671.L aux_sym_6671.Lie
variable {n m r : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {J : aux_sym_3583 n ℝ} {J' : aux_sym_3583 m ℝ} {E : aux_sym_6424}
  {A : Matrix (Fin r) (Fin r) ℤ} {U : aux_sym_5898 n}

theorem aux_sym_178 (σ : ℂ ≃+* ℂ) (v : aux_sym_3583 n ℂ) : σ ∘ (aux_sym_3042 ℂ α *ᵥ v) = aux_sym_3042 ℂ α *ᵥ (σ ∘ v) :=
  funext fun i => by simp [aux_sym_3042, mulVec, dotProduct]
theorem aux_sym_212 (v : aux_sym_3583 n ℂ) : star (aux_sym_3042 ℂ α *ᵥ v) = aux_sym_3042 ℂ α *ᵥ star v := funext fun i => by simp [aux_sym_3042, mulVec, dotProduct]
theorem aux_lem_20155 {R : Type} [Field R] [CharZero R] : Submodule.span R (aux_sym_10744 R '' (U.map α.mulVecLin : aux_sym_5898 m)) =
    (Submodule.span R (aux_sym_10744 R '' U)).map (aux_sym_3042 R α).mulVecLin := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [mulVecLin_apply, aux_sym_2247]
theorem aux_lem_410 (P : AuxNs2409 L J E A U) (h : aux_sym_10518 L L' α) (aux_sym_5952 : aux_sym_4062 α * ad L ℝ J = ad L' ℝ J' * aux_sym_4062 α) (ne : ∀ i, aux_sym_3042 ℂ α *ᵥ P.e i ≠ 0)
    {U' : aux_sym_5898 m} (e : U.map α.mulVecLin = U') : ∃ P' : AuxNs2409 L' J' E A U', P'.μ = P.μ ∧ (P.aux_sym_142 → P'.aux_sym_142) := by
  subst e
  have b : ∀ x y, aux_sym_1028 L' ℂ (aux_sym_3042 ℂ α *ᵥ x) (aux_sym_3042 ℂ α *ᵥ y) = aux_sym_3042 ℂ α *ᵥ aux_sym_1028 L ℂ x y := fun x y => ((h.aux_decl_221 ℂ).aux_sym_1028 x y).symm
  have j : ∀ y, aux_sym_1028 L' ℂ (aux_sym_135 J') (aux_sym_3042 ℂ α *ᵥ y) = aux_sym_3042 ℂ α *ᵥ aux_sym_1028 L ℂ (aux_sym_135 J) y := fun y => by
    have q : aux_sym_3042 ℂ α = (aux_sym_4062 α).map ofRealHom := Matrix.ext fun _ _ => by simp [aux_sym_3042, aux_sym_4062]
    have := congrArg (fun M => M.map ofRealHom) aux_sym_5952
    simp only [Matrix.map_mul, ← q] at this
    rw [aux_sym_1028, aux_sym_1028, mulVec_mulVec, mulVec_mulVec, complex_eq_lem_106, complex_eq_lem_106]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : aux_sym_3583 n ℂ, (∀ k, v k ∈ E) → ∀ k, (aux_sym_3042 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (aux_sym_3042 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => aux_sym_3042 ℂ α *ᵥ P.e i, fun i => aux_sym_3042 ℂ α *ᵥ P.f i, P.c, P.μ, P.aux_sym_1814, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_⟩
  · rw [aux_sym_212, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [aux_sym_178, j, P.aux_sym_4448, mulVec_smul]
  · rw [b, b, aux_sym_178, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (aux_lem_20155 (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (aux_sym_178 σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (aux_sym_178 σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [aux_sym_178, b]
    exact P.aux_sym_407 _ (c W a) u σ k l
  · simp only [aux_sym_178, b, a k l, mulVec_zero, and_self]

namespace aux_sym_4373
variable (P : AuxNs2409 L J E A U)
include P
theorem aux_sym_60 : ∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U := fun x a y b => by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have := P.gen.1.1 (aux_sym_10744 ℂ x) (Submodule.subset_span ⟨x, a, rfl⟩) (aux_sym_10744 ℂ y) (Submodule.subset_span ⟨y, b, rfl⟩)
  rw [aux_sym_1028, aux_eq_lem_13835, aux_sym_2247] at this
  exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun e _)).mp (aux_sym_4674.1 this φ)
theorem aux_sym_35 {β : aux_sym_5046 n ℚ} (h : ∀ x ∈ U, β *ᵥ x = x) (i : Fin r) : aux_sym_3042 ℂ β *ᵥ P.e i = P.e i :=
  Submodule.span_le (p := LinearMap.eqLocus (aux_sym_3042 ℂ β).mulVecLin LinearMap.id).2
    (by rintro _ ⟨x, a, rfl⟩; exact (aux_sym_2247 β x).trans (congrArg _ (h x a))) (P.gen.1.2 (RingEquiv.refl ℂ) i)
theorem aux_sym_82 (σ : ℂ ≃+* ℂ) (i : Fin r) : σ ∘ P.e i ≠ 0 := fun h =>
  (P.mem i).1 (funext fun k => σ.map_eq_zero_iff.1 (congrFun h k))
theorem conj (σ σ' : ℂ ≃+* ℂ) (h : ∀ a ∈ E, σ' a = star (σ a)) : P.μ σ' = -P.μ σ := funext fun i => by
  have e : σ' ∘ P.e i = star (σ ∘ P.e i) := funext fun k => h _ ((P.mem i).2.1 k).1
  have s : aux_sym_1028 L ℂ (aux_sym_135 J) (star (σ ∘ P.e i)) = star (aux_sym_1028 L ℂ (aux_sym_135 J) (σ ∘ P.e i)) := funext fun k => by
    simp [aux_sym_1028, complex_eq_lem_106, mulVec, dotProduct]
  rw [P.aux_sym_4448, star_smul, ← e, P.aux_sym_4448] at s
  have := smul_left_injective ℂ (aux_sym_82 P σ' i) s
  have t : I * (P.μ σ' i : ℂ) = I * ((-P.μ σ i : ℤ) : ℂ) := by simpa using this
  exact Int.cast_injective (mul_left_cancel₀ I_ne_zero t)
end aux_sym_4373
theorem aux_ne_zero_lem_798 (P : AuxNs2409 L J E A ⊤) (a : J ∈ aux_sym_8060 L) (b : J ≠ 0) : ∃ σ, P.μ σ ≠ 0 := not_forall.1 fun h => b (by
  have : _ ≤ LinearMap.ker (ad L ℂ (aux_sym_135 J)).mulVecLin := P.gen.2 ⟨fun x u y v => by
    rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [aux_sym_1028, aux_sym_211, u, v, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero], fun σ i => (P.aux_sym_4448 σ i).trans (by simp [h])⟩
  have z : aux_sym_135 J = 0 := aux_eq_zero_lem_300 a (ext_of_mulVec_single fun i =>
    (LinearMap.mem_ker.1 (this (aux_sym_4674.2 fun _ => trivial))).trans (zero_mulVec _).symm)
  exact funext fun i => ofReal_eq_zero.1 (congrFun z i))
end aux_sym_6671.Top.U
