import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.MatrixLinearNs1700
open Module Matrix

variable {ι T : Type}

theorem matrix_linear_eq_lem_8984 (s : Q ≃+* Q) (e : ℕ) (u u' : ι → Q) :
    prod_eq_lem_2 e (sum_iff_lem_44 u (s ∘ u')) = fun W => prod_eq_lem_2 e u (Prod.fst ∘ W) * s (prod_eq_lem_2 e u' (Prod.snd ∘ W)) := by
  funext W
  simp only [prod_eq_lem_2, sum_iff_lem_44, Function.comp_apply, map_prod, Finset.prod_mul_distrib]

theorem matrix_linear_eq_lem_12104 (x : T → ι → Q) (s : Q ≃+* Q) (e : ℕ) (p : T × T) :
    prod_eq_lem_2 e (matrixDef_400 x s p) = fun W => prod_eq_lem_2 e (x p.1) (Prod.fst ∘ W) * s (prod_eq_lem_2 e (x p.2) (Prod.snd ∘ W)) :=
  matrix_linear_eq_lem_8984 s e (x p.1) (x p.2)

def matrixLinearDef_1088 (ι : Type) : ((Fin 2 → ι) × (Fin 2 → ι)) × ((Fin 2 → ι) × (Fin 2 → ι)) ≃
    (Fin 2 → ι × ι) × (Fin 2 → ι × ι) where
  toFun v := (fun i => (v.1.1 i, v.2.1 i), fun i => (v.1.2 i, v.2.2 i))
  invFun W := ((Prod.fst ∘ W.1, Prod.fst ∘ W.2), (Prod.snd ∘ W.1, Prod.snd ∘ W.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_mem_lem_1864 [Fintype ι] (s : Q ≃+* Q) (F G : (Fin 2 → ι) × (Fin 2 → ι) → Q) :
    (∑ V, F V) * s (∑ V, G V) = ∑ W : (Fin 2 → ι × ι) × (Fin 2 → ι × ι),
      F (Prod.fst ∘ W.1, Prod.fst ∘ W.2) * s (G (Prod.snd ∘ W.1, Prod.snd ∘ W.2)) := by
  rw [map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (matrixLinearDef_1088 ι) _ _ (fun _ => rfl)

def matrixDef_200 [Fintype ι] (L : CoreArithmeticNs1810 ι) (s : Q ≃+* Q) : CoreArithmeticNs1810 (ι × ι) :=
  Matrix.of fun k W => L (k.1.1, k.2.1) (Prod.fst ∘ W.1, Prod.fst ∘ W.2) *
    s (L (k.1.2, k.2.2) (Prod.snd ∘ W.1, Prod.snd ∘ W.2))

theorem matrix_linear_eq_lem_1384 [Fintype ι] (L : CoreArithmeticNs1810 ι) (s : Q ≃+* Q) (u u' w w' : ι → Q) (k : (ι × ι) × (ι × ι)) :
    schemes_curves_eq_lem_2 (matrixDef_200 L s) (sum_iff_lem_44 u (s ∘ u')) (sum_iff_lem_44 w (s ∘ w')) k =
      schemes_curves_eq_lem_2 L u w (k.1.1, k.2.1) * s (schemes_curves_eq_lem_2 L u' w' (k.1.2, k.2.2)) := by
  simp only [schemes_curves_eq_lem_2, matrix_linear_eq_lem_8984]
  simp only [Matrix.mulVec, dotProduct, matrixDef_200, Matrix.of_apply, sum_iff_lem_44]
  rw [sum_mem_lem_1864]
  refine Fintype.sum_congr _ _ (fun W => ?_)
  simp only [map_mul]
  ring

theorem matrix_linear_prop_lem_1494 [Fintype ι] [AddCommGroup T] (x : T → ι → Q) (L : CoreArithmeticNs1810 ι) (s : Q ≃+* Q)
    (h : MatrixLinearStruct4 x L) : MatrixLinearStruct4 (matrixDef_400 x s) (matrixDef_200 L s) where
  ne p := by
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (h.ne p.2)
    have h1 := congrFun h0 (i, j)
    simp only [matrixDef_400, sum_iff_lem_44, Function.comp_apply, Pi.zero_apply] at h1 hi hj
    exact mul_ne_zero hi ((map_ne_zero s).2 hj) h1
  add p q := by
    obtain ⟨c₁, hc₁, e₁⟩ := h.add p.1 q.1
    obtain ⟨c₂, hc₂, e₂⟩ := h.add p.2 q.2
    refine ⟨c₁ * s c₂, mul_ne_zero hc₁ ((map_ne_zero s).2 hc₂), ?_⟩
    funext k
    simp only [matrixDef_400]
    rw [matrix_linear_eq_lem_1384, e₁, e₂]
    simp only [Pi.smul_apply, smul_eq_mul, sum_iff_lem_44, Function.comp_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, map_mul]
    ring

def submoduleDef_184 (s : Q ≃+* Q) (f g : T → Q) : T × T → Q := fun z => f z.1 * s (g z.2)

theorem submodule_mem_lem_158 (s : Q ≃+* Q) (A : Set (T → Q)) {f g : T → Q}
    (hf : f ∈ Submodule.span Q A) (hg : g ∈ Submodule.span Q A) :
    submoduleDef_184 s f g ∈ Submodule.span Q (Set.image2 (submoduleDef_184 s) A A) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span ⟨f, hf, g, hg, rfl⟩
    | zero =>
      have e : submoduleDef_184 s f (0 : T → Q) = 0 := by
        funext z; simp only [submoduleDef_184, Pi.zero_apply, map_zero, mul_zero]
      rw [e]; exact Submodule.zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ =>
      have e : submoduleDef_184 s f (g₁ + g₂) = submoduleDef_184 s f g₁ + submoduleDef_184 s f g₂ := by
        funext z; simp only [submoduleDef_184, Pi.add_apply, map_add]; ring
      rw [e]; exact Submodule.add_mem _ h₁ h₂
    | smul c g _ h =>
      have e : submoduleDef_184 s f (c • g) = s c • submoduleDef_184 s f g := by
        funext z; simp only [submoduleDef_184, Pi.smul_apply, smul_eq_mul, map_mul]; ring
      rw [e]; exact Submodule.smul_mem _ _ h
  | zero =>
    have e : submoduleDef_184 s (0 : T → Q) g = 0 := by
      funext z; simp only [submoduleDef_184, Pi.zero_apply, zero_mul]
    rw [e]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ =>
    have e : submoduleDef_184 s (f₁ + f₂) g = submoduleDef_184 s f₁ g + submoduleDef_184 s f₂ g := by
      funext z; simp only [submoduleDef_184, Pi.add_apply]; ring
    rw [e]; exact Submodule.add_mem _ h₁ h₂
  | smul c f _ h =>
    have e : submoduleDef_184 s (c • f) g = c • submoduleDef_184 s f g := by
      funext z; simp only [submoduleDef_184, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ _ h

theorem submodule_eq_lem_320 (s : Q ≃+* Q) {A B : Set (T → Q)} (h : Submodule.span Q A = Submodule.span Q B) :
    Submodule.span Q (Set.image2 (submoduleDef_184 s) A A) = Submodule.span Q (Set.image2 (submoduleDef_184 s) B B) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨f, hf, g, hg, rfl⟩
  · exact submodule_mem_lem_158 s B (by rw [← h]; exact Submodule.subset_span hf) (by rw [← h]; exact Submodule.subset_span hg)
  · exact submodule_mem_lem_158 s A (by rw [h]; exact Submodule.subset_span hf) (by rw [h]; exact Submodule.subset_span hg)

theorem matrix_linear_eq_lem_82 {I K α γ : Type} (gy : I → γ) (convexMeasureDef_464 : K → α) (F : α → α → γ) (p q : I → K)
    (h : ∀ J, gy J = F (convexMeasureDef_464 (p J)) (convexMeasureDef_464 (q J))) (hs : ∀ k₁ k₂, ∃ J, p J = k₁ ∧ q J = k₂) :
    Set.range gy = Set.image2 F (Set.range convexMeasureDef_464) (Set.range convexMeasureDef_464) := by
  ext y; constructor
  · rintro ⟨J, rfl⟩; exact ⟨_, ⟨p J, rfl⟩, _, ⟨q J, rfl⟩, (h J).symm⟩
  · rintro ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, rfl⟩
    obtain ⟨J, h₁, h₂⟩ := hs k₁ k₂
    exact ⟨J, by rw [h, h₁, h₂]⟩

theorem matrix_linear_prop_lem_2296 [AddCommGroup T] (x : T → ι → Q) (s : Q ≃+* Q) (C : ℕ) (h : CoreArithmeticNs1732 x C) :
    CoreArithmeticNs1732 (matrixDef_400 x s) C := by
  intro ν a b hb
  obtain ⟨c, hc, h_mem_hyp_2074⟩ := h ν a b hb
  refine ⟨fun z => c z.1 * s (c z.2), fun z => mul_ne_zero (hc _) ((map_ne_zero s).2 (hc _)), ?_⟩
  have e1 : Set.range (fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (matrixDef_400 x s) (2 ^ ν) a b z J) =
      Set.image2 (submoduleDef_184 s) (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J)
        (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J) := by
    refine matrix_linear_eq_lem_82 _ _ _ (fun J => (Prod.fst ∘ J.1, Prod.fst ∘ J.2)) (fun J => (Prod.snd ∘ J.1, Prod.snd ∘ J.2))
      (fun J => ?_) (fun k₁ k₂ => ⟨(fun i => (k₁.1 i, k₂.1 i), fun i => (k₁.2 i, k₂.2 i)), rfl, rfl⟩)
    funext z
    simp only [submoduleDef_184, row, matrix_linear_eq_lem_12104]
    simp only [sum_iff_lem_44, Prod.smul_fst, Prod.smul_snd, map_mul]
    ring
  have e2 : Set.range (fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) => prod_eq_lem_2 (a * 4 ^ ν + b) (matrixDef_400 x s z) w) =
      Set.image2 (submoduleDef_184 s) (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => prod_eq_lem_2 (a * 4 ^ ν + b) (x z) w)
        (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => prod_eq_lem_2 (a * 4 ^ ν + b) (x z) w) := by
    refine matrix_linear_eq_lem_82 _ _ _ (fun w => Prod.fst ∘ w) (fun w => Prod.snd ∘ w)
      (fun w => ?_) (fun k₁ k₂ => ⟨fun i => (k₁ i, k₂ i), rfl, rfl⟩)
    funext z
    simp only [submoduleDef_184, matrix_linear_eq_lem_12104]
  show Submodule.span Q (Set.range fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (matrixDef_400 x s) (2 ^ ν) a b z J) =
      Submodule.span Q (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) =>
        prod_eq_lem_2 (a * 4 ^ ν + b) (matrixDef_400 x s z) w)
  rw [e1, e2]
  exact submodule_eq_lem_320 s h_mem_hyp_2074

end CanonicalHeights.P.MatrixLinearNs1700

theorem CanonicalHeights.P.sum_iff_lem_44 : CanonicalHeights.MatrixLinearStruct144 := by
  intro ι T _ _ x L s hc
  exact ⟨⟨_, CanonicalHeights.P.MatrixLinearNs1700.matrix_linear_prop_lem_1494 x L s hc⟩, fun C h => CanonicalHeights.P.MatrixLinearNs1700.matrix_linear_prop_lem_2296 x s C h⟩
