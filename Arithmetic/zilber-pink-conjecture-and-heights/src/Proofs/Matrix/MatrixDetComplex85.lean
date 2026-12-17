import Proofs.Matrix.MatrixTraceComplexDefs
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.K
open aux_sym_6671 Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [AuxNs165 K E] {T : aux_sym_4578 K} {L : MatrixSumStruct n} {D : AuxStruct54}
open aux_sym_10665 (aux_sym_4497 aux_sym_6806)

theorem aux_lem_29125 [aux_sym_5919 T] [aux_sym_5171 T s] [Field E] [aux_sym_7723 K E] [aux_sym_2733 s (aux_decl_368 K E) i] [aux_sym_9112 s D.L j] : aux_sym_7622 T s (fun _ (g : aux_sym_5046 D.n E) => N.AuxNs120 D g) (max i j + 16) :=
  have h := (inferInstance : aux_sym_7622 T s (fun _ (g : aux_sym_5046 D.n E × Unit) => IsUnit g.1.det ∧ ∀ x, g.1 * ad D.L E x = ad D.L E (g.1 *ᵥ x) * g.1) _)
  (h.comp _ _ _ (h' := aux_decl_215 h.c)).up'
instance aux_sym_7622.aux_decl_416 [aux_sym_5919 T] [aux_sym_5171 T s] [Field E] [aux_sym_7723 K E] [aux_sym_2733 s (aux_decl_368 K E) i] [aux_sym_9112 s D.L j] [AuxNs165 K α] {f : α → aux_sym_5046 D.n E} [aux_sym_3981 T s f k] :
    aux_sym_7622 T s (fun _ a => N.AuxNs120 D (f a)) (max (max i j + 16) k + 2) := aux_lem_29125.aux_decl_138 α f k
variable [aux_sym_5171 auxDef_4665 s] [AuxNs165 ℝ α]
theorem aux_mem_lem_1164 [aux_sym_9112 s D.L j] : aux_sym_7622 auxDef_4665 s (fun _ y => y ∈ aux_sym_8060 D.L) (j + 23) :=
  have h := (inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (y : aux_sym_3583 D.n ℝ × Unit) => ad D.L ℝ y.1 ^ 3 = -ad D.L ℝ y.1 ∧ (D.aux_sym_6532 y.1).PosDef) _)
  (h.comp _ _ _ (h' := aux_decl_215 h.c)).up'
instance aux_sym_7622.aux_sym_8060 [aux_sym_9112 s D.L j] {f : α → aux_sym_3583 D.n ℝ} [aux_sym_3981 auxDef_4665 s f i] : aux_sym_7622 auxDef_4665 s (fun _ a => f a ∈ aux_sym_8060 D.L) (max (j + 23) i + 2) := aux_mem_lem_1164.aux_decl_138 α f i
instance aux_sym_7622.pp [aux_sym_9112 s D.L j] {f g : α → aux_sym_3583 D.n ℝ} [aux_sym_3981 auxDef_4665 s f i] [aux_sym_3981 auxDef_4665 s g k] :
    aux_sym_7622 auxDef_4665 s (fun _ a => f a ∈ D.pp (g a)) (max j (max i k) + 14) :=
  (aux_sym_7622.aux_lem_21103 (S := fun _ v y => ∃ x, ad D.L ℝ y *ᵥ x = v) inferInstance α f g i k).up'
instance aux_sym_7622.aux_sym_10934 [aux_sym_9112 s D.L j] {f : α → aux_sym_5046 D.n ℂ} {g : α → aux_sym_3583 D.n ℝ} [aux_sym_3981 auxDef_4665 s f i] [aux_sym_3981 auxDef_4665 s g k] :
    aux_sym_7622 auxDef_4665 s (fun _ a => D.AuxNs5301 (f a) (g a)) (max j (max i k) + 30) :=
  (aux_sym_7622.aux_lem_21103 (S := fun _ v y => D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.aux_sym_68 y) * v * D.aux_sym_68 y = 0) inferInstance α f g i k).up'
instance aux_sym_4950.co [aux_sym_9112 s D.L j] : aux_sym_4950 auxDef_4665 s (fun p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ => D.co p.1 p.2) (j + 50) :=
  ⟨(inferInstance : aux_sym_6047 auxDef_4665 s (fun p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ =>
    I • ((D.pm p.2 * D.pm p.1 + (1 - D.pm p.2) * (1 - D.pm p.1))⁻¹ *ᵥ (D.pm p.2 *ᵥ aux_sym_135 p.1))) _).up'⟩
variable [aux_sym_4596 s D j]
omit [AuxNs165 ℝ α] in
theorem aux_mem_lem_1671 : aux_sym_7622 auxDef_4665 s (fun _ y => y ∈ D.X) (j + 45) :=
  (inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (y : aux_sym_3583 D.n ℝ) => ∃ b : aux_sym_3583 D.n ℝ, ((1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ b = 0 ∧
    PosDef (D.aux_sym_6532 D.y₀ * (1 - ad D.L ℝ b ^ 2) : aux_sym_5046 D.n ℝ)) ∧
    ((1 - ad D.L ℝ b)⁻¹ * (1 + ad D.L ℝ b)) *ᵥ D.y₀ = y) _).up'.aux_decl_314 fun _ y => by
      exact (Set.ext_iff.1 (L.aux_lem_25823 _ D.L _ D.mem).1.image_eq y).symm
instance aux_sym_7622.aux_sym_94 {f : α → aux_sym_3583 D.n ℝ} [aux_sym_3981 auxDef_4665 s f i] : aux_sym_7622 auxDef_4665 s (fun _ a => f a ∈ D.X) (max (j + 45) i + 2) := aux_mem_lem_1671.aux_decl_138 α f i
instance aux_sym_7622.aux_sym_5026 {f : α → aux_sym_5046 D.n ℝ} [aux_sym_3981 auxDef_4665 s f i] : aux_sym_7622 auxDef_4665 s (fun _ a => aux_sym_4497 D (f a)) (max i j + 55) :=
  ((inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (g : aux_sym_5046 D.n ℝ × Unit) => N.AuxNs120 D g.1 ∧ ∀ y ∈ D.X, g.1 *ᵥ y ∈ D.X) _).aux_lem_21103
    (S := fun _ g _ => aux_sym_4497 D g) α f (fun _ => ()) i i (v := ⟨⟨(aux_sym_7622.const (h := ⟨Fintype.card_sum.trans_le
      (aux_sym_2733.aux_sym_73 (aux_sym_3981.p (T := auxDef_4665) (f := f)).g.c).le⟩)).aux_decl_314 fun _ _ => iff_true_intro rfl⟩⟩)).up'
section
variable {x y : α → aux_sym_3583 D.n ℝ} [u : aux_sym_3981 auxDef_4665 s x k] [v : aux_sym_3981 auxDef_4665 s y l]
instance aux_sym_7622.aux_lem_20500 {g : α → aux_sym_5046 D.n ℂ} [aux_sym_3981 auxDef_4665 s g i] : aux_sym_7622 auxDef_4665 s (fun _ a => N.complexDef_122 D (g a) (x a) (y a)) (max (max i j) (max k l) + 55) :=
  (aux_sym_7622.aux_lem_21103 (S := fun _ g (p : aux_sym_3583 D.n ℝ × aux_sym_3583 D.n ℝ) => p.2 ∈ D.X ∧ D.aux_sym_68 p.2 *ᵥ (aux_sym_135 p.2 - g *ᵥ aux_sym_135 p.1) = aux_sym_135 p.2 - g *ᵥ aux_sym_135 p.1)
    inferInstance α g (fun a => (x a, y a)) i _ (v := ⟨u.p.mk' v.p⟩)).up'
instance aux_sym_7622.aux_sym_79 {g : α → aux_sym_3583 D.n ℂ} [aux_sym_3981 auxDef_4665 s g i] : aux_sym_7622 auxDef_4665 s (fun _ a => D.aux_sym_1065 (g a) (x a) (y a)) (max (max i j) (max k l) + 80) :=
  (aux_sym_7622.aux_lem_20500 (g := fun a => D.e2 (g a))).up'
end
instance aux_sym_4950.aux_sym_9256 : aux_sym_4950 auxDef_4665 s (fun p : aux_sym_5046 D.n ℂ × aux_sym_3583 D.n ℝ => D.aux_sym_9256 p.1 p.2) (j + 70) :=
  ⟨(aux_sym_6047.comp₂ (g := fun (g : aux_sym_5046 D.n ℂ) ξ => (D.aux_sym_68 D.y₀ * g * D.e2 ξ * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀)).det) aux_sym_6047.aux_sym_9366 _ Prod.fst
    (fun p : aux_sym_5046 D.n ℂ × aux_sym_3583 D.n ℝ => D.co D.y₀ p.2) _ _).up'⟩
instance aux_sym_4950.aux_sym_6847 : aux_sym_4950 auxDef_4665 s (D.co D.y₀) (j + 55) := ⟨(aux_sym_4950.co.p.comp₂ _ (fun _ => D.y₀) (fun y => y) _ _).up'⟩
instance aux_sym_4950.aux_sym_6806 : aux_sym_4950 auxDef_4665 s (aux_sym_6806 D) (j + 62) :=
  ⟨(aux_sym_6047.comp (g := fun ξ : aux_sym_3583 D.n ℂ => D.e2 (-star ξ)) aux_sym_4950.aux_sym_68.p _ (D.co D.y₀) _ (h' := ⟨aux_sym_4950.aux_sym_6847.p⟩)).up'⟩
instance aux_sym_4950.aux_decl_156 : aux_sym_4950 auxDef_4665 s (aux_sym_10665.aux_decl_156 D) (j + 85) :=
  ⟨(aux_sym_4950.aux_sym_6833.p.comp _ _ _ (h' := ⟨aux_sym_4950.aux_sym_9256.p.comp₂ _ (aux_sym_10665.aux_sym_6806 D) (fun y => y) _ _ (u := ⟨aux_sym_4950.aux_sym_6806.p⟩)⟩)).up'⟩

example {R : ℕ} (aux_sym_3597 : auxDef_5810) (h : aux_sym_2788 D R) : aux_sym_6662 (A 150 R) fun b : ℝ => ∀ y ∈ D.X, ‖y‖ * aux_sym_10665.aux_decl_156 D y ≤ b ∧ ‖D.co D.y₀ y‖ ≤ b := by
  have := aux_sym_3597.aux_sym_10768 h.1
  have : aux_sym_4596 (aux_sym_10768 h.1) D 0 := ⟨h⟩
  exact aux_lem_13881 (aux_sym_10768 h.1) 150

end aux_sym_4729.K
