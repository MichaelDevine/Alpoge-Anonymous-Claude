import Proofs.Matrix.MatrixDetFinrankEqZero6
import Proofs.Polynomial.PolyMatrixDet73
import Proofs.Norm.NormLe3
import Proofs.Matrix.MatrixTraceComplexDefs
import Proofs.Matrix.MatrixSubmoduleComplexEqZero3

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace AuxNs5875.E
open Matrix aux_sym_6671 aux_sym_6671.L AuxNs1671 aux_sym_4729.K aux_sym_4729.AuxNs924 Filter
open AuxNs1671.S hiding eq_zero_of_submodule_linear_map_lem_3 aux_sym_7951
open aux_sym_4729 (aux_sym_6058 A aux_sym_1701 auxDef_6426 AuxNs165 aux_decl_368 auxDef_4665)
open aux_sym_9078 (aux_sym_6975 AuxNs196)
open aux_sym_2832 (aux_sym_241 auxDef_11792)
variable {s : Sc} {n m g r i j l R : ℕ} {D : aux_sym_2482 n} {K σ τ : Type} [Field K] [CharZero K] [Fintype σ] [Fintype τ]

instance aux_sym_6769 {x : aux_sym_3583 n ℚ} [aux_sym_8737 ℚ s x j] : aux_sym_8737 K s (aux_decl_221 K x) (j + 1) := ⟨fun y => (aux_sym_8737.aux_sym_138 (q := x y.1)).al y.2⟩
instance aux_sym_3979 {A : Matrix σ τ ℚ} [aux_sym_8737 ℚ s A j] : aux_sym_8737 K s (aux_sym_3042 K A) (j + 1) := .h_step_52066
instance aux_decl_363 : aux_sym_8737 K s (2 : aux_sym_5046 n K) 2 := ⟨one_add_one_eq_two (R := aux_sym_5046 n K) ▸ aux_sym_13 s 2⟩
instance aux_sym_2291 : aux_sym_8737 ℚ s (J (Fin g) ℚ) 2 := aux_sym_6188 (by
  rintro (x | x) (y | y) <;> simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;> exact aux_decl_274 s _)
theorem aux_sym_9789 [aux_sym_2733 s g i] {c : ℚ} {a : AuxNs196 g ℚ} {v : aux_sym_2832.aux_sym_8656 g r ℚ} {S : aux_sym_2832.AuxNs4330 r ℚ} [aux_sym_8737 ℚ s c i] [aux_sym_8737 ℚ s a i] [aux_sym_8737 ℚ s v i] [aux_sym_8737 ℚ s S i] :
    aux_sym_4729.AuxNs4330 (s.aux_sym_326 (i + 6)) (aux_sym_241 c a v S) := fun x y => by
  obtain ⟨x | x | x, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective x <;> obtain ⟨y | y | y, rfl⟩ := (aux_sym_2832.aux_sym_7858 g r).surjective y <;>
    simp only [aux_sym_241, aux_sym_2832.aux_sym_7739, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromCols_apply_inl, fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr] <;> exact aux_decl_274 s _
variable [u : aux_sym_9112 s D.L 0] [aux_sym_8737 ℚ s D.w 0]
instance aux_sym_3954 : aux_sym_8737 K s (W D K) 4 := ⟨by unfold W; exact aux_sym_13 s _⟩
instance h_step_49416 : aux_sym_8737 K s (AuxNs49 D K) 9 := have := u.dim; ⟨by unfold AuxNs49; exact aux_sym_13 s _⟩
instance aux_eq_lem_10443 : aux_sym_8737 K s (aux_sym_918 D K) 9 := have := u.dim; ⟨by unfold aux_sym_918; exact aux_sym_13 s _⟩
instance h_step_10694 : aux_sym_8737 K s (aux_sym_3199 D K) 9 := have := u.dim; ⟨by unfold aux_sym_3199; exact aux_sym_13 s _⟩
instance h_step_3409 {χ : aux_sym_3583 n ℚ} [aux_sym_8737 ℚ s χ 0] : aux_sym_8737 ℚ s (AuxNs30 D ℚ χ) 15 := have := u.dim; ⟨by unfold AuxNs30; exact aux_sym_13 s _⟩
instance aux_sym_10075 {x : aux_sym_3583 n ℚ} [aux_sym_8737 ℚ s x j] : aux_sym_8737 ℚ s (aux_sym_8248 D ℚ x) (j + 14) := by
  have := u.dim
  have : aux_sym_8737 ℚ s (D.w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ D.w) 8 := ⟨aux_sym_13 s _⟩
  have : aux_sym_8737 ℚ s ((D.w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ D.w)⁻¹ • aux_sym_9261 D.L ℚ *ᵥ D.w) 10 := ⟨aux_sym_13 s _⟩
  exact ⟨by unfold aux_sym_8248; exact aux_sym_13 s _⟩
instance aux_sym_3888 {α : Type} [AuxNs165 ℝ α] {f : α → aux_sym_3583 n ℝ} [h : aux_sym_3623 ℝ s f i] [aux_sym_2733 s l 0] : aux_sym_7622 auxDef_4665 s (fun _ a => f a ∈ aux_sym_8744 D.L D.w ℝ l) (i + 9) :=
  have := u.dim; have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.p.c⟩
  (aux_sym_7622.eq (f := fun a => W D ℝ *ᵥ f a) (g := fun a => (l : ℝ) • f a)).up

theorem aux_le_lem_54 [aux_sym_2733 s r 0] {J₀ : aux_sym_3583 n ℝ} (h : AuxNs94 D J₀) (χ : Fin r → aux_sym_3583 n ℚ) [aux_sym_8737 ℚ s χ 0] (p : ∀ j, S.aux_sym_7951 D J₀ (aux_decl_221 ℝ (χ j))) :
    ∃ g ≤ r * n, ∃ k : aux_sym_9860 D g r, k.χ = χ ∧ ∀ j, aux_sym_8737 ℚ s (k.F j) (20 * (r * n) + 20) ∧ k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * AuxNs30 D ℚ (χ j)) := by
  have := u.dim
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → aux_sym_3583 n ℚ) →ₗ[ℚ] (Fin r → aux_sym_3583 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ AuxNs30 D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (AuxNs30 D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (aux_sym_918 D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, aux_sym_341]
  have aux_sym_519 : ∀ {t x y}, aux_sym_8737 ℚ s x (t + 20) → aux_sym_8737 ℚ s y (t + 20) → aux_sym_8737 ℚ s (B x y) (t + 25) := fun _ _ => ⟨hB _ _ ▸ aux_sym_13 s _⟩
  obtain ⟨g, aux_sym_8265, b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := eq_zero_of_submodule_linear_map_lem_3 B (fun u v => by
      simp only [hB, aux_eq_lem_6191, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [aux_eq_lem_10312, dotProduct_neg])
    (fun t => {x | aux_sym_8737 ℚ s x (10 * t + 20)}) (fun _ _ _ _ q => ⟨q.up⟩) (fun t x (a : aux_sym_8737 _ _ _ _) y (b : aux_sym_8737 _ _ _ _) =>
      ⟨have := aux_sym_519 b a; ⟨aux_sym_13 s _⟩, fun z (c : aux_sym_8737 _ _ _ _) => have := aux_sym_519 a c; have := aux_sym_519 b c; ⟨aux_sym_13 s _⟩⟩) (r * n) 0
    (Submodule.pi Set.univ fun _ => G D ℚ 1) ((Submodule.finrank_le _).trans (by simp [Module.finrank_pi_fintype])) (fun v m => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun j _ => ?_
      rw [← (aux_lem_15571 (m j trivial)).2.1, pi_eq_sum_univ' (v j), mulVec_sum, ← LinearMap.coe_single ℚ (fun _ : Fin r => aux_sym_3583 n ℚ), map_sum]
      refine sum_mem fun i _ => ?_
      rw [mulVec_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨sg j _, ⟨fun y => by
        change aux_sym_1701 _ (Pi.single (M := fun _ => aux_sym_3583 n ℚ) j _ y.1 y.2.1)
        rw [Pi.single_apply]
        split_ifs <;> exact aux_decl_274 s _⟩⟩)) fun v m q => funext fun j => by_contra fun z => by
      have e : AuxNs30 D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (AuxNs30 D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, aux_eq_lem_6191, (aux_lem_15571 (aux_sym_341 _)).2.1] at this
        rwa [aux_eq_lem_6191])
      have m' : aux_decl_221 ℝ (v j) ∈ G D ℝ 1 := aux_sym_5801 (Rat.castHom ℝ) (m j trivial)
      have := aux_eq_lem_6191 (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ aux_decl_221 ℝ (v j)) (aux_decl_221 ℝ (v j))
      rw [← aux_eq_lem_6858, aux_sym_4256, e, (aux_lem_15571 m').2.1, (aux_lem_15571 (aux_lem_12509 (j := 0) h.1 m')).2.1, aux_eq_lem_10312 (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, aux_sym_1305, f1, f2, aux_sym_2616⟩ : ∃ F : Fin r → Matrix (Fin n) (aux_sym_6975 g) ℚ, (∀ j, aux_sym_8737 ℚ s (F j) (20 * (r * n) + 20)) ∧ (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ AuxNs30 D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (AuxNs30 D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j => aux_sym_6188 fun a i => (aux_sym_8407 i).2.up (by omega) (j, a, ()), fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) ((aux_sym_8407 i).1 j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← aux_sym_6691, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, AuxNs30 D ℚ (χ j) * aux_sym_918 D ℚ = AuxNs30 D ℚ (χ j) ∧ (aux_sym_918 D ℚ)ᵀ * AuxNs30 D ℚ (χ j) = AuxNs30 D ℚ (χ j) := fun j =>
    ⟨aux_lem_10768 fun u v => by rw [← mulVec_mulVec, aux_eq_lem_6191, aux_eq_lem_6191, (aux_lem_15571 (aux_sym_341 _)).2.1], aux_lem_10768 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_6191, aux_eq_lem_6191, (aux_lem_15571 (aux_sym_341 _)).2.1]⟩
  have aux_sym_4775 : ∀ M : Matrix (aux_sym_6975 g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have aux_sym_7073 : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * AuxNs30 D ℚ (χ j))) = if i = j then aux_sym_918 D ℚ else 0 := fun i j => aux_eq_lem_4159 fun v => by
    have := congrFun (aux_sym_5404 ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * AuxNs30 D ℚ (χ j))) *ᵥ v) - Pi.single j (aux_sym_918 D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => aux_sym_3583 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, aux_sym_2616, mulVec_mulVec, aux_sym_4775, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, aux_sym_8265, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * AuxNs30 D ℚ (χ j)), F, ?_, aux_sym_7073, fun i j => ?_⟩, rfl, fun j => ⟨aux_sym_1305 j, rfl⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, aux_sym_2616, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, aux_sym_4775, ← Matrix.mul_assoc, ← transpose_mul, aux_sym_7073]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]


theorem aux_lem_21112 [aux_sym_2733 s g 0] [aux_sym_2733 s r 0] (k : aux_sym_9860 D g r) [aux_sym_8737 ℚ s k.χ 0] [∀ j, aux_sym_8737 ℚ s (k.F j) 0]
    (e : ∀ j, k.E j = -J (Fin g) ℚ * ((k.F j)ᵀ * AuxNs30 D ℚ (k.χ j))) (x : aux_sym_3583 n ℚ) [aux_sym_8737 ℚ s x 1] :
    aux_sym_8737 ℚ s (k.s ℚ x) 30 ∧ aux_sym_4729.AuxNs4330 (s.aux_sym_326 36) (k.ρ₀ ℚ x) := by
  have := u.dim
  have : ∀ j, aux_sym_8737 ℚ s (k.E j) 19 := fun j => ⟨e j ▸ aux_sym_13 s _⟩
  have : aux_sym_8737 ℚ s (k.s ℚ x) 30 := ⟨aux_sym_13 s _ (b := diagonal fun j => 2 * aux_decl_221 ℚ (k.χ j) ⬝ᵥ aux_sym_3199 D ℚ *ᵥ x)⟩
  have : aux_sym_8737 ℚ s (k.v ℚ x) 30 := ⟨aux_sym_13 s _ (b := of fun i j => (k.E j *ᵥ x) i)⟩
  have : aux_sym_8737 ℚ s (k.a ℚ x) 30 := ⟨aux_sym_13 s _ (b := ∑ j, k.E j * ad D.L ℚ x * k.F j - aux_sym_8248 D ℚ x • 1)⟩
  have : aux_sym_8737 ℚ s (-aux_sym_8248 D ℚ x) 30 := ⟨aux_sym_13 s _⟩
  have : aux_sym_2733 s g 30 := ⟨aux_sym_5 s _ _⟩
  exact ⟨inferInstance, aux_sym_9789 (i := 30)⟩
end AuxNs5875.E
