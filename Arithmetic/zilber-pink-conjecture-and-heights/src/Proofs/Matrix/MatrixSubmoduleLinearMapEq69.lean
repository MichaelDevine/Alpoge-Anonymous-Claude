import Proofs.Matrix.MatrixSubmoduleLinearMap77

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.aux_sym_7646
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S
open aux_sym_9078 (aux_sym_6975 aux_sym_2941 AuxNs196 aux_sym_822 aux_sym_345 aux_sym_5458)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_7739 aux_sym_175 aux_sym_7858 aux_sym_8656 AuxNs4330 aux_sym_358 aux_sym_267 AuxNs3229 aux_decl_405)
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)

theorem aux_eq_lem_12438 {R : Type} [Field R] [CharZero R] (γ : aux_sym_5527 n) : aux_sym_3042 R (aux_sym_5088 γ) = γ.1.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_lem_692 (γ : aux_sym_5527 n) : aux_sym_5088 γ * aux_sym_5088 γ⁻¹ = 1 ∧ aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 := aux_eq_lem_10532 γ
theorem aux_sym_1641 {G : ℕ} (β β' : aux_sym_5458 G) : aux_sym_345 (β * β').1 = aux_sym_345 β.1 * aux_sym_345 β'.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_eq_lem_4341 {G : ℕ} : aux_sym_345 (1 : aux_sym_5458 G).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_13438 {G : ℕ} (β : aux_sym_5458 G) : aux_sym_345 β.1 * aux_sym_345 β⁻¹.1 = 1 ∧ aux_sym_345 β⁻¹.1 * aux_sym_345 β.1 = 1 := by
  rw [← aux_sym_1641, ← aux_sym_1641, mul_inv_cancel, inv_mul_cancel, aux_eq_lem_4341, and_self]
theorem aux_sym_1714 {L : MatrixSumStruct n} {G : aux_sym_5046 n ℚ} : aux_sym_10576 L G ↔ aux_sym_10576 L (aux_sym_3042 ℝ G) :=
  ⟨fun h x => of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_4021, aux_sym_6485, S.aux_eq_lem_3564, S.aux_eq_lem_3564, aux_eq_lem_13155, h], fun h x => eq_of_matrix_lem_194 (R := ℝ) (by
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, show aux_sym_3042 ℝ (ad L ℚ x) = _ from aux_eq_lem_10227 (Rat.castHom ℝ) x, show aux_sym_3042 ℝ (ad L ℚ _) = _ from aux_eq_lem_10227 (Rat.castHom ℝ) _, h,
      show (Rat.castHom ℝ ∘ x) = aux_decl_221 ℝ x from rfl, aux_sym_4256]; rfl)⟩
theorem aux_sym_10627 {E : AuxStruct54} {δ : aux_sym_5527 E.n} (h : aux_sym_6671.auxDef_4889 E.L E.y₀ δ) : aux_sym_10576 E.L (aux_sym_5088 δ) := aux_eq_lem_13218 h
theorem mem_of_linear_map_lem_7 {R : Type} [Field R] [CharZero R] {s : aux_sym_3583 n R} (h : s ∈ G D R 2) (φ : R →ₗ[ℚ] ℚ) : φ ∘ s ∈ G D ℚ 2 := by
  rw [← (aux_sym_8228 h).2.2, ← aux_eq_lem_5326, aux_eq_lem_13155]; exact aux_sym_1112 _
theorem eq_of_linear_map_lem_10 {R a : Type} [Field R] [CharZero R] {x y : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = φ ∘ y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_linear_map_lem_18 fun φ => funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem complex_lem_30 {x : B.P r} : (μ ∈ aux_sym_94 D μ₀ ∧ x = e.σ μ) ↔
    x ∈ B.X r ∧ aux_sym_135 x.2 = aux_sym_3042 ℂ e.α *ᵥ (I • μ) ∧ aux_sym_2832.aux_sym_8744 x.1 = ex ℂ e.ρ ((2 * I) • μ) := by
  rw [e.pt, mulVec_smul, map_smul]; rfl
theorem aux_sym_653 (m : μ ∈ aux_sym_94 D μ₀) : e.σ μ ∈ B.X r ∧ aux_sym_135 (e.σ μ).2 = aux_sym_3042 ℂ e.α *ᵥ (I • μ) ∧ aux_sym_2832.aux_sym_8744 (e.σ μ).1 = ex ℂ e.ρ ((2 * I) • μ) :=
  (complex_lem_30 e).1 ⟨m, rfl⟩
theorem aux_eq_lem_14818 (m : μ ∈ aux_sym_94 D μ₀) (m' : μ' ∈ aux_sym_94 D μ₀) (h : e.σ μ = e.σ μ') : μ = μ' := by
  obtain ⟨-, p, q⟩ := aux_sym_653 e m
  obtain ⟨-, p', q'⟩ := aux_sym_653 e m'
  rw [h, p', mulVec_smul, mulVec_smul] at p
  rw [h, q', map_smul, map_smul] at q
  refine eq_of_linear_map_lem_10 fun φ => inj e ?_ ?_
  · rw [← eq_of_matrix_linear_map_lem_5, ← eq_of_matrix_linear_map_lem_5, smul_right_injective _ (by simp) q]
  · rw [← aux_eq_lem_13155, ← aux_eq_lem_13155, smul_right_injective _ I_ne_zero p]
theorem complex_eq_lem_468 : aux_sym_2832.aux_sym_13 (aux_sym_2832.aux_decl_215 g 𝔲) = (aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ))).map (ex ℂ e.ρ) := by
  rw [aux_sym_2832.submoduleDef_84, Submodule.map_span, Set.image_image, aux_sym_2832.aux_sym_13, show (aux_sym_2832.aux_decl_215 g 𝔲 : Set _) = e.ρ '' D.u from
    Set.ext fun A => (e.aux_sym_4960.2 A).trans (by simp [eq_comm]), Set.image_image]
  refine congrArg _ (Set.image_congr fun x _ => of_linear_map_lem_17 fun φ => ?_)
  rw [eq_of_matrix_linear_map_lem_5, ← one_smul ℂ (aux_sym_2832.toC _), show aux_sym_2832.toC (e.ρ x) = aux_sym_3042 ℂ _ from rfl, eq_of_matrix_lem_18, ← map_smul]
  exact congrArg _ (funext fun i => by simpa [mul_comm] using (φ.map_smul (x i) 1).symm)
theorem aux_lem_7323 {s} (h : s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact aux_sym_5801 (Rat.castHom ℂ) (D.low m)) h
theorem aux_decl_67 {s} (h : s ∈ G D ℂ 2) : aux_sym_3042 ℂ e.α *ᵥ s = 0 := eq_zero_of_linear_map_lem_18 fun φ => by rw [aux_eq_lem_13155, aux_eq_zero_lem_1253 e (mem_of_linear_map_lem_7 h φ)]
def aux_sym_10170 (μ : aux_sym_3583 n ℂ) : aux_sym_3583 n ℝ := fun i => (2 * I * μ i).re
theorem aux_sym_7256 (m : μ ∈ aux_sym_94 D μ₀) : aux_sym_3042 ℝ e.α *ᵥ aux_sym_10170 μ = (2 : ℝ) • (e.σ μ).2 := eq_of_linear_map_lem_10 fun φ => by
  have := aux_eq_lem_13155 (φ ∘ₗ reLm.restrictScalars ℚ) e.α ((2 * I) • μ)
  rw [aux_eq_lem_13155]
  refine this.symm.trans ?_
  rw [mul_smul, mulVec_smul, ← (aux_sym_653 e m).2.1]
  exact funext fun i => by simp [aux_sym_135]

def AuxNs297 (β : AuxNs196 (g + r) ℚ) (δ : aux_sym_5046 B.D.n ℚ) (γ : aux_sym_5046 n ℚ) : Prop := e.α * γ = δ * e.α ∧ ∀ x, e.ρ (γ *ᵥ x) * β = β * e.ρ x
theorem aux_sym_9384 : AuxNs297 e 1 1 1 := ⟨by simp, by simp⟩
section
variable {e} {β β' : AuxNs196 (g + r) ℚ} {δ δ' : aux_sym_5046 B.D.n ℚ} {γ γ' : aux_sym_5046 n ℚ}
theorem AuxNs297.aux_sym_62 (h : AuxNs297 e 1 1 γ) : γ = 1 := aux_eq_lem_4159 fun v => inj e (by simpa using h.2 v) (by rw [mulVec_mulVec, h.1]; simp)
variable (h : AuxNs297 e β δ γ)
include h
theorem AuxNs297.aux_decl_274 (x : aux_sym_3583 n ℚ) : e.α *ᵥ γ *ᵥ x = δ *ᵥ e.α *ᵥ x := by rw [mulVec_mulVec, h.1, mulVec_mulVec]
theorem AuxNs297.mul (h' : AuxNs297 e β' δ' γ') : AuxNs297 e (β * β') (δ * δ') (γ * γ') :=
  ⟨by rw [← Matrix.mul_assoc, h.1, Matrix.mul_assoc, h'.1, Matrix.mul_assoc],
    fun x => by rw [← mulVec_mulVec, ← mul_assoc, h.2, mul_assoc, h'.2, mul_assoc]⟩
theorem AuxNs297.aux_decl_130 (i : β' * β = 1) (j : δ' * δ = 1) (k : γ * γ' = 1) : AuxNs297 e β' δ' γ' := by
  refine ⟨by rw [← Matrix.one_mul e.α, ← j, Matrix.mul_assoc δ', ← h.1, Matrix.mul_assoc, Matrix.mul_assoc, k, h.1, ← Matrix.mul_assoc δ' δ, j]; simp,
    fun x => ?_⟩
  have := h.2 (γ' *ᵥ x)
  rw [mulVec_mulVec, k, one_mulVec] at this
  rw [← one_mul (_ * β'), ← i, mul_assoc, ← mul_assoc β, ← this, mul_assoc, mul_eq_one_comm.1 i, mul_one]
theorem AuxNs297.ext (i : β * β' = 1) {x y} (p : e.ρ y * β = β * e.ρ x) (q : e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : γ *ᵥ x = y :=
  inj e (by rw [← mul_one (e.ρ _), ← i, ← mul_assoc, h.2, ← p, mul_assoc, i, mul_one]) (by rw [h.aux_decl_274, q])
theorem AuxNs297.aux_sym_41 (i : β * β' = 1) (j : aux_sym_10576 B.D.L δ) : aux_sym_10576 D.L γ := fun x => aux_eq_lem_4159 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h.ext i ?_ (by rw [aux_eq_lem_4675, aux_eq_lem_4675, h.aux_decl_274, h.aux_decl_274, j.aux_sym_1028])
  simp only [(e.aux_sym_1028 _).2.2, sub_mul, mul_sub, mul_assoc, h.2]
  simp only [← mul_assoc, h.2]
end
variable (a : AuxStruct182)
include a
theorem aux_sym_4629 {γ₀ : AuxNs196 g ℚ} (s : γ₀ ∈ symplecticGroup (Fin g) ℚ) (b : aux_sym_8656 g r ℚ) (c t) {A} (v S) (h : aux_sym_2941 A) :
    aux_sym_175 γ₀ b c * aux_sym_241 t A v S = aux_sym_241 t (γ₀ * A * γ₀⁻¹) (γ₀ * v - γ₀ * A * γ₀⁻¹ * b + t • b)
      (S + aux_sym_6869 b (γ₀ * v) - (2 : ℚ)⁻¹ • aux_sym_6869 b (γ₀ * A * γ₀⁻¹ * b) + (2 * t) • c) * aux_sym_175 γ₀ b c :=
  (((a.l.fld_164 g r).1 ℚ).2.2 γ₀ s b c).2.2 t A v S h
section
variable {e} {β : aux_sym_5458 (g + r)} {δ : aux_sym_5527 B.D.n} (p : AuxNs3229 β) (q : aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ)
include p
theorem complex_eq_lem_311 {T} (m : T ∈ aux_sym_2832.aux_sym_10858 g r) : aux_sym_9078.aux_sym_47 β.1 T ∈ aux_sym_2832.aux_sym_10858 g r ∧ aux_sym_2832.aux_sym_8744 (aux_sym_9078.aux_sym_47 β.1 T) * aux_sym_3042 ℂ (aux_sym_345 β.1) = aux_sym_3042 ℂ (aux_sym_345 β.1) * aux_sym_2832.aux_sym_8744 T := by
  obtain ⟨u, v, -⟩ := (a.l.aux_sym_8447 g r T m).2.2.2 _ ((a.l.fld_164 g r).2.2.1 β p).1
  rw [(a.G.f.fld_1768 _).1, v, mul_assoc, show (aux_sym_2832.toC _)⁻¹ * aux_sym_3042 ℂ (aux_sym_345 β.1) = 1 from nonsing_inv_mul _
    (isUnit_det_of_right_inverse (B := aux_sym_3042 ℂ (aux_sym_345 β⁻¹.1)) ((eq_of_matrix_lem_643 _ _).symm.trans (by rw [(aux_eq_lem_13438 β).1, aux_eq_lem_9661]))), mul_one]
  exact ⟨u, rfl⟩
include q
theorem AuxNs297.aux_sym_8472 {γ} (h : AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) γ) (m : μ ∈ aux_sym_94 D μ₀) :
    aux_sym_3042 ℂ γ *ᵥ μ ∈ aux_sym_94 D μ₀ ∧ (aux_sym_9078.aux_sym_47 β.1 (e.σ μ).1, aux_sym_47 δ (e.σ μ).2) = e.σ (aux_sym_3042 ℂ γ *ᵥ μ) := by
  obtain ⟨x, u, v⟩ := aux_sym_653 e m
  obtain ⟨y, z⟩ := complex_eq_lem_311 a p x.1
  refine (complex_lem_30 e).2 ⟨⟨y, q.2.subset ⟨_, x.2, rfl⟩⟩, ?_, ?_⟩
  · rw [← mulVec_smul, mulVec_mulVec, ← eq_of_matrix_lem_643, h.1, eq_of_matrix_lem_643, ← mulVec_mulVec, ← u, aux_sym_47, eq_of_matrix_lem_759, ← aux_eq_lem_12438, ← eq_of_ring_hom_lem_161 ofRealHom]; rfl
  · rw [← mul_one (aux_sym_2832.aux_sym_8744 _), ← mul_one (ex _ _ _), ← aux_eq_lem_9661, ← (aux_eq_lem_13438 β).1, eq_of_matrix_lem_643, ← mul_assoc, ← mul_assoc, z, v, ← mulVec_smul]
    exact congrArg (· * _) (of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_4021, aux_sym_6485, eq_of_matrix_linear_map_lem_5, eq_of_matrix_linear_map_lem_5, aux_eq_lem_13155, h.2])
theorem AuxNs297.aux_decl_416 {γ : aux_sym_5527 n} (h : AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ)) (p' : AuxNs3229 β⁻¹) (q' : aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ⁻¹) :
    auxDef_4889 D μ₀ (γ.1.map Int.cast) := by
  rw [← aux_eq_lem_12438]
  refine ⟨(isUnit_det_of_right_inverse (B := aux_sym_3042 ℝ (aux_sym_5088 γ⁻¹)) (by rw [← eq_of_matrix_lem_643, (aux_lem_692 γ).1, aux_eq_lem_9661])).ne_zero,
    aux_sym_1714.1 (h.aux_sym_41 (aux_eq_lem_13438 β).1 (aux_sym_10627 q)), fun s m => eq_of_linear_map_lem_10 fun φ => ?_, ?_⟩
  · obtain ⟨γ₀, u, b, c, -, v⟩ := (((a.l.fld_164 g r).1 ℚ).1 _).1 ((a.l.fld_164 g r).2.2.1 β p).1
    have m := mem_of_linear_map_lem_7 m φ
    rw [aux_eq_lem_13155]
    refine h.ext (aux_eq_lem_13438 β).1 ?_ (by rw [aux_eq_zero_lem_1253 e m, mulVec_zero])
    rw [aux_decl_48 e a m, v, aux_sym_4629 a u _ _ _ _ _ (by simp [aux_sym_2941])]; simp [aux_sym_6869]
  · rw [show (aux_sym_3042 ℝ (aux_sym_5088 γ)).map ofReal = _ from eq_of_ring_hom_lem_161 ofRealHom _]
    refine Set.Subset.antisymm (by rintro _ ⟨μ, m, rfl⟩; exact (h.aux_sym_8472 a p q m).1) fun μ m =>
      ⟨_, ((h.aux_decl_130 (aux_eq_lem_13438 β).2 (aux_lem_692 δ).2 (aux_lem_692 γ).1).aux_sym_8472 a p' q' m).1, ?_⟩
    simp only [mulVec_mulVec, ← eq_of_matrix_lem_643, (aux_lem_692 γ).1, aux_eq_lem_9661, one_mulVec]
end
variable (m : μ ∈ aux_sym_94 D μ₀)
include m
theorem of_linear_map_complex_lem_10 (φ : ℂ →ₗ[ℚ] ℚ) : e.ρ (φ ∘ ((2 * I) • μ)) =
    aux_sym_241 (φ I) ((aux_sym_267 (aux_sym_822 (aux_sym_358 (e.σ μ).1))).map φ) (aux_sym_2167 e (φ ∘ ((2 * I) • μ))) (aux_sym_6886 e (φ ∘ ((2 * I) • μ))) := by
  obtain ⟨x, -, v⟩ := aux_sym_653 e m
  obtain ⟨t, h⟩ := (aux_sym_5602 e a (φ ∘ ((2 * I) • μ))).1
  have k := eq_of_matrix_linear_map_lem_5 e.ρ φ ((2 * I) • μ)
  rw [← v, (a.l.aux_sym_8447 g r _ x.1).2.2.1] at k
  refine h.trans (((a.l.aux_sym_1008 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨(Nat.eq_zero_or_pos r).imp_right fun o => ?_, ?_, rfl, rfl⟩)
  · have := congrFun (congrFun (k.trans h) (aux_sym_7858 g r (.inr (.inr ⟨0, o⟩)))) (aux_sym_7858 g r (.inr (.inr ⟨0, o⟩)))
    rwa [map_apply, aux_lem_24679, aux_lem_24679, eq_comm] at this
  · exact (congrArg aux_sym_2832.aux_sym_8626 k).symm.trans (congrArg (Matrix.map · φ) ((a.l.aux_sym_1008 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
theorem eq_of_linear_map_lem_11 (φ : ℝ →ₗ[ℚ] ℚ) : (aux_sym_822 (aux_sym_358 (e.σ μ).1)).map φ = aux_decl_77 e (φ ∘ aux_sym_10170 μ) :=
  .trans (Matrix.ext fun _ _ => rfl) (aux_decl_453 e a (of_linear_map_complex_lem_10 e a m (φ ∘ₗ reLm.restrictScalars ℚ))).1.symm
omit m in
theorem aux_lem_9409 : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ aux_sym_94 D μ₀, ∀ x, x = φ ∘ ((2 * I) • μ) → e.ρ x = aux_sym_241 1 0 (aux_sym_2167 e x) (aux_sym_6886 e x) ∧ AuxNs49 D ℚ *ᵥ x = -D.w := by
  obtain ⟨φ, h⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  replace h : φ 1 = 1 := by simpa using LinearMap.congr_fun h 1
  refine ⟨φ ∘ₗ imLm.restrictScalars ℚ, fun μ m x hx => ?_⟩
  have k := of_linear_map_complex_lem_10 e a m (φ ∘ₗ imLm.restrictScalars ℚ)
  rw [← hx, show (aux_sym_267 _).map (φ ∘ₗ imLm.restrictScalars ℚ) = 0 from Matrix.ext fun _ _ => φ.map_zero, show (φ ∘ₗ imLm.restrictScalars ℚ) I = 1 from h] at k
  refine ⟨k, inj e ?_ ?_⟩
  · rw [show AuxNs49 D ℚ *ᵥ x = x + (-1 : ℚ) • aux_sym_918 D ℚ *ᵥ x + (-1 : ℚ) • aux_sym_3199 D ℚ *ᵥ x by linear_combination (norm := module) aux_decl_456 (D := D) x]
    simp only [map_add, map_smul, map_neg, e.inj.2.2.1, neg_neg]
    rw [k, aux_decl_137 e a (aux_sym_341 x), aux_decl_48 e a (aux_sym_1112 x), (aux_sym_5409 e a x).2.1, (aux_sym_5409 e a x).2.2]
    simp only [((a.l.aux_sym_1008 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp [aux_sym_2832.aux_sym_237]
  · rw [aux_sym_1668, mulVec_neg, aux_sym_7481, hx, ← aux_eq_lem_13155, mul_smul, mulVec_smul, ← (aux_sym_653 e m).2.1]
    exact funext fun i => by simp [aux_sym_135]
include e in
theorem complex_eq_lem_172 (h₀ : μ₀ ∈ aux_sym_8060 D) {s} (h : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  rw [add_mulVec, one_mulVec, aux_eq_lem_10312, aux_eq_lem_7754 (aux_sym_1853 h₀) μ h]
  by_cases o : r = 0
  · subst o
    rw [show s = 0 from eq_zero_of_linear_map_lem_18 fun φ => inj e (by
      rw [aux_decl_48 e a (mem_of_linear_map_lem_7 h φ), aux_decl_48 e a (G D ℚ 2).zero_mem, Subsingleton.elim (aux_sym_6886 e _) (aux_sym_6886 e 0)]) (by rw [aux_eq_zero_lem_1253 e (mem_of_linear_map_lem_7 h φ), mulVec_zero])]
    simp
  · have : aux_sym_8248 D ℂ ((2 * I) • μ) + I = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_add, ← (((a.l.aux_sym_1008 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((aux_sym_198 e a h₀ _).symm.trans (of_linear_map_complex_lem_10 e a m φ))).1.resolve_left o, aux_sym_8248, aux_eq_lem_12763]
      exact add_neg_cancel _
    rw [aux_sym_8248, smul_dotProduct, ← aux_sym_8248, smul_eq_mul] at this
    rw [show 2 * aux_sym_8248 D ℂ μ = -1 from mul_left_cancel₀ I_ne_zero (by linear_combination this)]
    simp
end AuxNs1671.aux_sym_7646
