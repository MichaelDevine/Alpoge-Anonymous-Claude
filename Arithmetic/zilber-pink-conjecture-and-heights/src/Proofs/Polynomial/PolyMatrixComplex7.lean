import Proofs.Polynomial.PolyMatrixComplex6
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Polynomial.PolyMatrixSubgroupLe
import Proofs.MvPolynomial.MvpolyMatrixDet191
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.Ab.H
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 auxDef_10560)
open aux_sym_9078 (aux_sym_3628 AuxNs196)
def auxDef_583 (g M : ℕ) : Prop := ∀ D₀ n q p b c₁, auxDef_194 D₀ → aux_sym_6058 D₀ → 0 < b → 0 < p → aux_sym_8984 g M b → aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 p).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c₁)))))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 64) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) =>
  ∀ D ι r τ B 𝒥 Γ d k, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι B B → aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 → AuxNs5727 D Γ B → d ≤ B →
    AuxNs163 D 1 τ (fun _ => Γ) D.X d → AuxNs223 D τ M p b 𝒥 Γ B c₁ → AuxNs2654 D τ M p b 𝒥 Γ B c 1 k
def auxDef_2941 (g M : ℕ) : Prop := ∀ q p b c₁, 0 < b → aux_sym_8984 g M b → auxDef_3821 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 88)) (Sₜ := (aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 p).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c₁)))))) fun c D B _ t => ∀ r τ 𝒥 Γ k,
  aux_sym_8690 (g := g) D 1 r τ B q → aux_sym_4578 D 1 τ p b 𝒥 → AuxNs5727 D Γ B → AuxNs223 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, aux_sym_10258 D B' (t i) l → AuxNs2654 D τ M p b 𝒥 Γ (B + B') c₁ l k) → AuxNs2654 D τ M p b 𝒥 Γ B c 1 k
variable {D₀ : AuxStruct54} {y₀ : aux_sym_3583 D₀.n ℝ} {t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ} (W : aux_sym_6157 D₀ t₀)
variable (aux_sym_5739 : AuxNs4862) (aux_sym_4477 : AuxNs4294) (aux_sym_4363 : AuxNs4183) (C : AuxNs200 D₀ y₀ t₀) (n : ℕ)
include aux_sym_5739 aux_sym_4477 aux_sym_4363 C
theorem aux_le_lem_7566 (i : Fin 2) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)))) (aux_sym_4729.aux_sym_10314.aux_sym_326 68) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun π => π > 0 ∧ ∀ g M N q a b c, auxDef_583 g M → auxDef_2941 g M → aux_sym_5379 n g N → 0 < N → 0 < a → 0 < b → aux_sym_8984 g M (N * b) → aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 N).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 a).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))))))))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 89) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun e =>
    ∀ D ι X (t : Fin 2 → _) α l r τ 𝒥 M' k, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → AuxNs2478 D X α → l * α = α * t i → 0 < M' →
      M' ≤ X → AuxNs149 (g := g) M N b c (π * a) q D l r τ 𝒥 (D.aux_sym_5807 M') X → aux_sym_4141 W i (α * ι) l τ X c →
        AuxNs2654 D τ M (N * (π * a)) (N * b) (𝒥 ^ N) (D.aux_sym_5807 M') X e l k := by
  obtain ⟨u₀, C', u₁⟩ := W.ok i
  obtain ⟨q₁, aux_sym_8407, d1⟩ := (aux_le_lem_7525 aux_sym_5739 aux_sym_4477 aux_sym_4363 C.aux_sym_10990.1 (C.inv i).1 (C.inv i).2.1 u₀ n).ex
  obtain ⟨p₁, aux_sym_6691, d1⟩ := d1.ex
  obtain ⟨p₁', aux_sym_5404, aux_sym_9003, aux_sym_6212, d1⟩ := d1.ex
  choose H₀ φ₀ z₀ u₁ aux_sym_5578 using fun j => aux_sym_4729.aux_sym_10314.aux_exists_lem_397 (u₁ j)
  have : ∀ j, aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 W) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (H₀ j)) 0 := fun j => ⟨fun R s => ((aux_sym_5578 j).le R ((s i).2 j)).1⟩
  have : ∀ j, aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 W) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (φ₀ j)) 0 := fun j => ⟨fun R s => ((aux_sym_5578 j).le R ((s i).2 j)).2.1⟩
  clear aux_sym_5578
  have : aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 W) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (W.H i)) 0 := ⟨fun R s => (s i).1.1.1.1⟩
  have : aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 W) (aux_sym_4729.aux_sym_10314.intermediateFieldMatrixDef (W.H i)) 0 := ⟨fun R s => (s i).1.1.1.2⟩
  have : aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 W) (aux_sym_4729.aux_sym_10314.aux_sym_10208 (W.y i)) 0 := ⟨fun R s => (s i).1.1.2.1⟩
  have : aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 W) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (W.s i)) 0 := ⟨fun R s => (s i).1.1.2.2⟩
  have : aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 W) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (W.φ i)) 0 := ⟨fun R s => (s i).1.2.2.1⟩
  have : ∀ j, aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 W) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (W.s i j)) 0 := fun j => ⟨fun R s => (s i).1.1.2.2 j⟩
  have : aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (t₀ i)) 0 := ⟨fun R s => s i⟩
  choose q₂ aux_sym_9087 d2 using fun j => (aux_le_lem_7525 aux_sym_5739 aux_sym_4477 aux_sym_4363 C'.aux_sym_10990.1 (C'.inv j).1 (C'.inv j).2.1 (u₁ j) n).ex
  choose p₂ aux_sym_7089 d2 using fun j => (d2 j).ex
  choose p₂' aux_sym_4226 aux_sym_2337 aux_sym_4882 d2 using fun j => (d2 j).ex
  replace aux_sym_8407 : aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 q₁) (aux_sym_4729.aux_sym_10314.aux_sym_326 66) := inferInstance
  replace aux_sym_6691 : aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 p₁) (aux_sym_4729.aux_sym_10314.aux_sym_326 66) := inferInstance
  replace aux_sym_5404 : aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 p₁') (aux_sym_4729.aux_sym_10314.aux_sym_326 66) := inferInstance
  replace aux_sym_9087 : ∀ j, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (q₂ j)) (aux_sym_4729.aux_sym_10314.aux_sym_326 66) := fun j => inferInstance
  replace aux_sym_7089 : ∀ j, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (p₂ j)) (aux_sym_4729.aux_sym_10314.aux_sym_326 66) := fun j => inferInstance
  replace aux_sym_4226 : ∀ j, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (p₂' j)) (aux_sym_4729.aux_sym_10314.aux_sym_326 66) := fun j => inferInstance
  have : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n)))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (∏ j, p₂ j)) (aux_sym_4729.aux_sym_10314.aux_sym_326 67) := ⟨aux_sym_4729.aux_sym_10314.aux_sym_6738.le⟩
  have pp := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => aux_sym_2337 j
  refine ⟨p₁ * ∏ j, p₂ j, mul_pos aux_sym_9003 pp, fun g M N q a b c aux_sym_5355 aux_sym_9570 aux_sym_7413 aux_sym_3759 a0 aux_sym_3389 aux_sym_9404 => ?_⟩
  choose a₂ aux_sym_10896 using fun j => (((Finset.dvd_prod_of_mem p₂ (Finset.mem_univ j)).mul_right a).mul_left p₁')
  have a1 : ∀ j, 0 < a₂ j := fun j => Nat.pos_of_mul_pos_left (aux_sym_10896 j ▸ mul_pos aux_sym_6212 (mul_pos pp a0))
  have : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 N).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 a).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))))))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (∏ j, p₂ j)) (aux_sym_4729.aux_sym_10314.aux_sym_326 67) := ⟨aux_sym_4729.aux_sym_10314.aux_sym_6738.le⟩
  have aux_sym_3940 := fun j => aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 ((Nat.le_mul_of_pos_left _ (aux_sym_2337 j)).trans (aux_sym_10896 j).ge)
  replace aux_sym_3940 : ∀ j, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 N).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 a).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))))))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (a₂ j)) (aux_sym_4729.aux_sym_10314.aux_sym_326 68) := fun j => inferInstance
  obtain ⟨e₁, h_step_40029, d1⟩ := (d1 g q c).ex
  replace h_step_40029 : aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 N).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 a).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))))))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 e₁) (aux_sym_4729.aux_sym_10314.aux_sym_326 68) := inferInstance
  choose e₂ aux_sym_1136 d2 using fun j => (d2 j g (q * q₁) e₁).ex
  replace aux_sym_1136 : ∀ j, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 N).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 a).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))))))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (e₂ j)) (aux_sym_4729.aux_sym_10314.aux_sym_326 69) := fun j => inferInstance
  choose m h_step_54903 aux_sym_5355 using fun j => (aux_sym_5355 (H₀ j) n (q * q₁ * q₂ j) (N * (p₂' j * a₂ j)) (N * b) (e₂ j) (u₁ j).hom.1 (aux_sym_7269 C'.aux_sym_10990.1 C'.aux_sym_10990.2.1 (u₁ j))
    (mul_pos aux_sym_3759 aux_sym_3389) (mul_pos aux_sym_3759 (mul_pos (aux_sym_4882 j) (a1 j))) aux_sym_9404).ex
  replace h_step_54903 : ∀ j, aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 N).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 a).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))))))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (m j)) (aux_sym_4729.aux_sym_10314.aux_sym_326 70) := fun j => inferInstance
  obtain ⟨v, aux_sym_6589⟩ := aux_sym_4729.aux_sym_10314.aux_lem_7949 (P := fun e => ∀ X : ℕ, X + (X * 2 + 2) ^ c * X ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using aux_le_lem_928 (.X + (.X * 2 + 2) ^ c * .X))
  simp only [mul_comm _ 2] at aux_sym_6589
  have : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 N).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 a).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))))))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 v) (aux_sym_4729.aux_sym_10314.aux_sym_326 70) := ⟨aux_sym_4729.aux_sym_10314.aux_sym_6738.le⟩
  have : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 N).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 a).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))))))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (∑ j, (v + 2) * ((e₂ j + 2) * m j))) (aux_sym_4729.aux_sym_10314.aux_sym_326 71) := ⟨aux_sym_4729.aux_sym_10314.aux_sym_6738.le⟩
  have : aux_sym_4729.aux_sym_10314.aux_sym_5701 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 M).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 N).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 q).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 a).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 b).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))))))))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (N * (p₁' * ((∏ j, p₂ j) * a)))) (aux_sym_4729.aux_sym_10314.aux_sym_326 71) := ⟨aux_sym_4729.aux_sym_10314.aux_sym_6738.le⟩
  obtain ⟨e₃, _, -, aux_sym_9570⟩ := aux_sym_9570 (q * q₁) (N * (p₁' * ((∏ j, p₂ j) * a))) (N * b) (e₁ + ∑ j, (v + 2) * ((e₂ j + 2) * m j)) (mul_pos aux_sym_3759 aux_sym_3389)
    aux_sym_9404 _ _ _ C' n
  refine ⟨(e₁ + 2) * e₃, fun D ι X t α l r τ 𝒥 M' k s aux_sym_9054 aux_sym_10091 ex ia la M0 MX o aux_sym_3644 => ?_⟩
  rw [mul_assoc p₁] at o ⊢
  obtain ⟨H, φ, ι', r', h_step_48746, Γ', u, f1, f2, hn, x1, h_step_42661, -, o', g1, up⟩ :=
    d1 M N b _ D ι X _ α l l r τ 𝒥 _ s aux_sym_9054 aux_sym_10091 (fun _ => ex i) ia la (.inl rfl) o
  generalize (X + 2) ^ e₁ = Y at *
  obtain ⟨t', ex'⟩ := aux_lem_10058 _ H ι' _ _ (W.s i) C'.aux_sym_10990.1 u.hom.1 h_step_42661 fun j => (C'.inv j).2.2.1
  refine up k e₃ (aux_sym_9570 H ι' Y t' u.hom.1 hn h_step_42661 ex' r' _ _ Γ' k o'.aux_sym_3836 (aux_sym_7413 H 1 r' _ _ _ _ _ _ hn u.hom.1 o'.aux_sym_3836 ⟨_, _, _, aux_sym_5283 u.hom.1⟩ o'.aux_sym_10648)
    o'.lv (o'.mono le_rfl (Nat.le_add_right _ _)).aux_sym_7649 fun j B l' aux_sym_4565 => ?_)
  obtain ⟨d, dl, d0, aux_sym_3644⟩ := aux_sym_3644 H φ ι' t' (Y + B) j l' u f1 f2 (aux_lem_22153 h_step_42661 (by omega)) ex' (aux_lem_30871 aux_sym_4565 (by omega))
  have h1 := aux_sym_6589 (Y + B)
  have h2 : d * M' ≤ (2 * (Y + B) + 2) ^ c * (Y + B) := Nat.mul_le_mul (dl.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
  obtain ⟨α', h_step_18990, la'⟩ := aux_lem_30871 aux_sym_4565 (show B ≤ (Y + B + 2) ^ v by omega)
  rw [aux_sym_10896 j] at o' ⊢
  obtain ⟨G, χ, ι₂, r₂, h_step_45861, Γ₂, w, -, -, aux_sym_10007, aux_sym_9368, h_step_9344, aux_sym_3428, o₂, g2, h_step_7847⟩ := d2 j M N b _ H ι' _ _ α' l' 1 r' _ h_step_48746 Γ' u.hom.1 hn
    (aux_lem_22153 h_step_42661 (by omega)) (fun _ => ex' j) h_step_18990 la' (.inr rfl) (o'.mono (by omega) le_rfl)
  refine aux_lem_18039 (h_step_7847 k _ (aux_sym_5355 j G ι₂ r₂ _ _ _ Γ₂ (d * M') k w.hom.1 aux_sym_10007 h_step_9344 o₂.aux_sym_3836 (aux_sym_7413 G 1 r₂ _ _ _ _ _ _ aux_sym_10007 w.hom.1 o₂.aux_sym_3836
    ⟨_, _, _, aux_sym_5283 w.hom.1⟩ o₂.aux_sym_10648) o₂.lv (by omega) ⟨mul_pos d0 M0, fun K K0 aux_sym_5953 x hx x' hx' δ cg e => ?_⟩ o₂.aux_sym_7649)) le_rfl
      ((Finset.single_le_sum (f := fun j => (v + 2) * ((e₂ j + 2) * m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _))
  have fx := fun x hx => w.aux_sym_4418.le ⟨x, hx, rfl⟩
  obtain ⟨γ, m1, c1, a1, a2, a3⟩ := aux_sym_3644 (M' * K) (mul_pos M0 K0) (aux_sym_5953.mul_left _) _ ⟨_, fx x hx, rfl⟩ _ ⟨_, fx x' hx', rfl⟩ δ
    (mul_assoc d M' K ▸ cg) e
  obtain ⟨γ', aux_sym_1112, aux_sym_8407⟩ := g1 γ (aux_sym_10111 (dvd_mul_right _ _) m1) c1
  have inj : ∀ {D H : AuxStruct54} {l φ z}, MatrixStruct4 D l H φ z → Function.Injective fun x => aux_sym_816 φ x + z := fun u =>
    let ⟨_, k⟩ := aux_lem_32772 u; Function.LeftInverse.injective (g := fun x => aux_sym_816 _ x + _) k
  obtain ⟨γ₂, aux_sym_9946, aux_sym_6691⟩ := g2 γ' aux_sym_1112 (aux_sym_1126 u.hom.1 aux_sym_3428.1 aux_sym_3428.2 (o'.lv.1 aux_sym_1112) ((inj u).image_injective (by
    rw [← a1, Set.image_image, Set.image_image]; simp only [aux_sym_8407])) (fx x hx))
  refine ⟨γ₂, aux_sym_9946, by rw [mul_one, one_mul], (aux_decl_416 (o₂.lv.1 aux_sym_9946)).2, inj w (inj u ?_), fun y hy => ?_⟩
  · exact (congrArg (aux_sym_816 φ · + _) (aux_sym_6691 x)).trans ((aux_sym_8407 _).trans a2)
  · exact (congrArg τ ((congrArg (aux_sym_816 φ · + _) (aux_sym_6691 y)).trans (aux_sym_8407 _))).trans (a3 _ (u.aux_sym_4418.le ⟨_, (fx y hy.1).1, rfl⟩))
theorem aux_le_lem_8401 (cn : auxDef_10560) (mu : AuxNs1692) (aux_sym_9570 : auxDef_4023) (aux_sym_1543 : AuxNs4903) (aux_sym_8848 : AuxNs877) (aux_sym_8693 : aux_sym_6671.aux_sym_7303.AuxNs3599) (aux_sym_5342 : aux_sym_6671.aux_sym_7303.AuxNs1319) (aux_sym_5355 : aux_sym_6671.aux_sym_7303.AuxNs6537) (inr : aux_sym_6671.aux_sym_7303.AuxNs6267)
    (c g : ℕ) (q : ℚ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 c).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 q))))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 89) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun w => w > 0 ∧ aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 W).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 c).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 g).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 q))))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 90) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (e : ℕ) => ∀ η D ι X t B (α : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_5046 D.n ℚ) (r : Fin 2 → aux_sym_5046 D.n ℚ → Fin D.n → AuxNs196 g ℚ)
      (τ : Fin 2 → aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → aux_sym_3628 g) M k T, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → 0 < M → 3 ∣ M →
      (∀ l T x, (∀ i, aux_sym_10258 D B (t i) (l i)) → auxDef_11276 D (aux_sym_816 ι y₀) t η T l x → ∃ φ, AuxNs2893 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) →
      (∀ i l, aux_sym_10258 D B (t i) l → AuxNs2478 D B (α i l) ∧ l * α i l = α i l * t i ∧ aux_sym_8690 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧
        (∀ γ ∈ D.aux_sym_5807 3, ∀ T y, aux_sym_816 l y = y → AuxNs5263 D T y → ∃ φ, AuxNs2893 ((X + B + T + 2) ^ c) (τ i l y)
          (τ i (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) (aux_sym_47 γ y)) φ) ∧ aux_sym_4141 W i (α i l * ι) l (τ i l) (X + B) c) →
      ∀ β : ℝ, ((X + M + k + B + T + 2 : ℕ) : ℝ) ^ e ≤ β → ∃ F, AuxStruct302 D (aux_sym_816 ι y₀) t η (D.aux_sym_5807 M) B T (w * k) β F := by
  choose π _ h_step_47251 aux_le_lem_7566 using fun i => (aux_le_lem_7566 W aux_sym_5739 aux_sym_4477 aux_sym_4363 C n i).ex
  obtain ⟨M₀, m0, h⟩ := aux_sym_4729.aux_sym_10314.AuxNs1460.aux_decl_400 (aux_sym_4729.aux_sym_10314.AuxNs1460.aux_decl_400 (mu g) (aux_sym_5342 g)) (aux_sym_4729.aux_sym_10314.AuxNs1460.aux_decl_400 (aux_sym_5355 g) (inr g))
  obtain ⟨⟨⟨⟨b₁, aux_sym_8407, aux_sym_9404⟩, -⟩, aux_sym_5342⟩, aux_sym_5355, inr⟩ := h M₀ m0 dvd_rfl
  obtain ⟨p₀, b₀, p0, aux_sym_3389, aux_sym_1543⟩ := aux_sym_1543 n g q
  obtain ⟨N, aux_sym_3759, aux_sym_8848⟩ := aux_sym_8848 n g
  replace aux_sym_8848 : aux_sym_5379 n g N := fun D l r τ B q p b 𝒥 a s h u ⟨v, C, C0, e⟩ => aux_sym_8848 D l r τ B q p b 𝒥 C a s h v u C0 e
  have pp := mul_pos aux_sym_8407 (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => h_step_47251 j)
  choose a aux_sym_10896 using fun j => (((Finset.dvd_prod_of_mem π (Finset.mem_univ j)).mul_left b₁).mul_left p₀)
  replace aux_sym_9404 : aux_sym_8984 g M₀ (N * (b₀ * (b₁ * ∏ j, π j))) := fun δ s τ u v w => by
    rw [show N * (b₀ * (b₁ * ∏ j, π j)) = b₁ * (N * b₀ * ∏ j, π j) by ring, ← mul_assoc, pow_mul, aux_sym_9404 δ s τ u v w, ← pow_mul]
  generalize hε : b₁ * ∏ j, π j = ε at pp aux_sym_10896 aux_sym_9404
  have := aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 hε.ge
  have := fun j => aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 ((Nat.le_mul_of_pos_left _ (h_step_47251 j)).trans (aux_sym_10896 j).ge)
  clear hε
  have p1 := mul_pos p0 pp
  obtain ⟨c₁, aux_sym_8693⟩ := aux_sym_8693 (N * (p₀ * ε)) (N * (b₀ * ε)) n g q
  obtain ⟨c₂, aux_sym_5342⟩ := aux_sym_5342 n q (N * (p₀ * ε)) (N * (b₀ * ε)) c₁
  choose e _ aux_le_lem_7566 using fun i => (aux_le_lem_7566 i g M₀ N q (a i) (b₀ * ε) ((c + 2) * c₂ + c) aux_sym_5355 inr aux_sym_8848 aux_sym_3759 (Nat.pos_of_mul_pos_left (aux_sym_10896 i ▸ p1))
    (mul_pos aux_sym_3389 pp) aux_sym_9404).ex
  simp only [← aux_sym_10896] at aux_le_lem_7566
  obtain ⟨u, hu⟩ := aux_sym_4729.aux_sym_10314.aux_lem_7949 (P := fun e => ∀ X : ℕ, X + X ^ n ^ 2 + (X + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using aux_le_lem_928 (.X + .X ^ n ^ 2 + (.X + 2) ^ c))
  obtain ⟨v, aux_sym_6589⟩ := aux_sym_4729.aux_sym_10314.aux_lem_7949 (P := fun e' => ∀ X : ℕ, (X + 1) * ((X + 2) ^ u + X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i) ≤ (X + 2) ^ e') (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using aux_le_lem_928 ((.X + 1) * ((.X + 2) ^ u + .X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i)))
  refine ⟨_, mul_pos aux_sym_3759 p1, v, fun η D ι X t B α r τ M k T s aux_sym_9054 aux_sym_10091 ex M0 aux_sym_7414 aux_sym_3546 pl β hβ => ?_⟩
  obtain ⟨Y, x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ : ∃ Y, X + M + B ≤ Y ∧ M ^ D.n ^ 2 ≤ Y ∧ (X + B + 2) ^ c ≤ Y ∧
      ∀ j ≤ k + 1, ∀ f ≤ (c + 2) * c₂ + c + ∑ i, e i, (j : ℝ) * ((Y : ℝ) + T + k + 2) ^ f ≤ β := by
    have := hu (X + M + B)
    refine ⟨(X + M + B + 2) ^ u, by omega, le_trans (by gcongr <;> omega) (show (X + M + B) ^ n ^ 2 ≤ _ by omega),
      le_trans (by gcongr; omega) (show (X + M + B + 2) ^ c ≤ _ by omega), fun j a f b => le_trans ?_ hβ⟩
    have : (X + M + B + 2) ^ u ≤ (X + M + k + B + T + 2) ^ u := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast le_trans (by gcongr ?_ * ?_ ^ ?_ <;> omega) (aux_sym_6589 (X + M + k + B + T))
  obtain ⟨B₀, fr⟩ := aux_sym_288 (D := D)
  have aux_sym_3836 := fun i l h => aux_lem_30744 (pl i l h).2.2.1 aux_sym_9616
  have h_step_42661 := aux_lem_22153 aux_sym_10091 (show X ≤ Y by omega)
  have : ∀ i l, aux_sym_10258 D B (t i) l → ∃ 𝒥, aux_sym_7106 (b₀ * ε) (p₀ * ε) D l (τ i l) 𝒥 ∧ (∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), (𝒥 ^ N) y ≠ 0) ∧
      ∀ T y, aux_sym_816 l y = y → aux_sym_5458 D T y → ∀ T' ≥ (Y + T + 2) ^ c₁,
        aux_sym_9070 D (τ i l) B₀ (N * (p₀ * ε)) (N * (b₀ * ε)) (𝒥 ^ N) y T' ((T' + 2) ^ c₁) := fun i l h => by
    obtain ⟨𝒥, aux_sym_7167, aux_sym_4350⟩ := aux_sym_1543 D l _ _ _ aux_sym_9054 s (aux_sym_3836 i l h)
    obtain ⟨_, _, ld⟩ := aux_sym_5739 D₀ _ _ _ _ C.aux_sym_10990.1 (C.inv i).1 (C.inv i).2.1 (W.ok i).1 n
    obtain ⟨H, φ, -, u, -⟩ := ld D ι X _ B _ l s aux_sym_9054 aux_sym_10091 (fun _ => ex i) (pl i l h).1 (pl i l h).2.1
    have aux_sym_10648 : ∀ ζ : ℂ, ζ ≠ 0 → aux_sym_7106 (b₀ * ε) (p₀ * ε) D l (τ i l) fun x => ζ * 𝒥 x ^ ε := fun ζ z =>
      ⟨aux_sym_8660 ((aux_sym_10006 D).algebraMap_mem ζ).1 aux_sym_7167 ε, ‖ζ‖ ^ 2, by positivity, fun y m => by
        rw [pow_mul, pow_mul, ← aux_sym_4350 y m, norm_mul, norm_pow]; ring⟩
    obtain ⟨σ, h_step_6593, aux_sym_3823⟩ := aux_sym_8693 D l _ _ Y aux_sym_9054 s h_step_42661.2.2.2.2.1 (aux_sym_3836 i l h) _ B₀ fr (aux_sym_8848 D l _ _ _ _ _ _ _ aux_sym_9054 s (aux_sym_3836 i l h) ⟨H, φ, _, u⟩
      (aux_sym_10648 1 one_ne_zero))
    obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq σ aux_sym_3759
    have z := ne_zero_pow aux_sym_3759.ne' h_step_6593
    obtain ⟨_, _, -, -, sg⟩ := (aux_sym_3836 i l h).aux_sym_5619
    refine ⟨_, aux_sym_10648 ζ z, fun y m => pow_ne_zero N (mul_ne_zero z (pow_ne_zero _ fun o => (pow_pos (sg y m).1.2.det_pos b₀).ne (by
      rw [← aux_sym_4350 y m, o]; simp))), ?_⟩
    simpa only [Pi.pow_def, mul_pow, one_mul] using aux_sym_3823
  choose! 𝒥 aux_sym_10648 aux_sym_3336 aux_sym_3823 using this
  have aux_sym_6453 : ∀ i i' l l' γ T y φ, aux_sym_10258 D B (t i) l → aux_sym_10258 D B (t i') l' → γ ∈ D.aux_sym_5807 3 → aux_sym_816 l y = y → aux_sym_816 l' (aux_sym_47 γ y) = aux_sym_47 γ y → aux_sym_5458 D T y →
      AuxNs2893 ((X + B + T + 2) ^ c) (τ i l y) (τ i' l' (aux_sym_47 γ y)) φ → AuxNs173 ((Y + T + 2) ^ ((c + 2) * c₂ + c)) (Sum.elim
        (aux_sym_5955 D (τ i' l') M₀ (N * (b₀ * ε)) (𝒥 i' l' ^ N) (aux_sym_47 γ y)) (D.aux_sym_9256 (aux_sym_364 D γ) y ^ (N * (p₀ * ε)) •
          aux_sym_5955 D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y)) := fun i i' l l' γ T y φ h h' m f f' sp is => by
    have o : (X + B + T + 2) ^ c ≤ (X + B + T + 2) ^ c + (Y + T) := Nat.le_add_right _ _
    refine of_complex_lem_642 (aux_sym_5342 D l l' _ _ _ _ ((X + B + T + 2) ^ c + (Y + T)) B₀ _ _ γ φ y aux_sym_9054 s (aux_lem_22153 h_step_42661 (by omega)).2.2.2.2.1 fr
      (aux_lem_30744 (aux_sym_3836 i l h) (by omega)) (aux_lem_30744 (aux_sym_3836 i' l' h') (by omega)) m f f' (aux_lem_29261 sp (by omega)) ⟨is.1, is.2.1.imp fun _ a =>
        ⟨a.1, a.2.1.trans o, a.2.2⟩, is.2.2.1.trans (Nat.cast_le.2 o), is.2.2.2⟩ (aux_sym_3336 i l h y ⟨sp.1.1, f⟩)
      (aux_sym_3336 i' l' h' _ ⟨(aux_lem_17380 m sp).1.1, f'⟩) fun T' a => ?_) ?_ one_ne_zero one_ne_zero fun _ => rfl
    · replace a := (Nat.pow_le_pow_left (show Y + T + 2 ≤ _ by omega) c₁).trans a
      exact ⟨aux_sym_3823 i l h T y f sp T' a, aux_sym_3823 i' l' h' T _ f' (aux_lem_17380 m sp) T' a⟩
    · exact_mod_cast aux_decl_53 (t := Y + T) (Nat.pow_le_pow_left (show X + B + T + 2 ≤ _ by omega) c) (Nat.zero_le _) le_rfl (Nat.le_add_right _ c)
  have aux_sym_2187 := aux_sym_10111 (D := D) aux_sym_7414
  have ok : ∀ i l, aux_sym_10258 D B (t i) l → AuxNs149 M₀ N (b₀ * ε) ((c + 2) * c₂ + c) (p₀ * ε) q D l (r i l) (τ i l) (𝒥 i l) (D.aux_sym_5807 M) Y :=
    fun i l h => ⟨aux_sym_3836 i l h, aux_sym_10648 i l h, (aux_sym_5190 M0 aux_sym_7414).imp_right (.imp_right (le_trans' aux_sym_9368)), fun γ m a T y f sp => by
      obtain ⟨φ, is⟩ := (pl i l h).2.2.2.1 γ (aux_sym_2187 m) T y f sp.1
      have := (aux_mem_lem_43 (aux_sym_2187 m) ⟨sp.1.1, f⟩).2
      rw [aux_lem_11961 a] at is this
      exact aux_sym_6453 i i l l γ T y φ h h (aux_sym_2187 m) f this sp is⟩
  choose aux_sym_8905 aux_lem_14284 using fun x : aux_sym_9078.aux_sym_6119 g M₀ → ℂ => show ∃ a, x ≠ 0 → a ≠ 0 ∧ ∃ j, a = x j from
    (em (x = 0)).elim (fun o => ⟨0, absurd o⟩) fun o => (Function.ne_iff.1 o).elim fun j h => ⟨_, fun _ => ⟨h, j, rfl⟩⟩
  replace aux_lem_14284 := fun i l h y f (sp : aux_sym_5458 D T y) => aux_lem_14284 (aux_sym_5955 D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) fun o =>
    ((ok i l h).fr 1 (one_mem _) (by simp [aux_sym_3395]) T y f sp).1 (by
    rw [aux_sym_10665.P.aux_sym_324, o]; simp)
  have aux_sym_3929 := (mul_le_mul_of_nonneg_left (aux_le_lem_2002 (by positivity) (le_add_of_nonneg_right k.cast_nonneg) le_rfl) k.cast_nonneg).trans
    (aux_sym_647 k (by omega) _ (Nat.le_add_right _ _))
  refine ⟨fun i l y => aux_sym_8905 (aux_sym_5955 D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) ^ k, fun l x h kt => ?_, fun i l h => ?_⟩
  · obtain ⟨φ, is⟩ := aux_sym_3546 l T x h kt
    have := aux_sym_6453 0 1 _ _ 1 T x φ (h 0) (h 1) (one_mem _) (kt.2.1 0) (by rw [aux_sym_10665.P.aux_sym_324, kt.2.1]) kt.1 (by rwa [aux_sym_10665.P.aux_sym_324])
    rw [aux_sym_10665.P.aux_sym_324, show aux_sym_364 D 1 = 1 from aux_eq_lem_9070, aux_eq_lem_13875 cn kt.1.1.1, one_pow, one_smul] at this
    have o := fun i => aux_lem_14284 i _ (h i) x (kt.2.1 i) kt.1
    exact aux_lem_8397 this k aux_sym_3929 (Function.ne_iff.2 ⟨0, pow_ne_zero _ (o 0).1⟩) (Fin.forall_fin_two.2
      ⟨(o 0).2.elim fun j a => ⟨.inr j, congrArg (· ^ k) a⟩, (o 1).2.elim fun j a => ⟨.inl j, congrArg (· ^ k) a⟩⟩)
  obtain ⟨aux_sym_7635, aux_sym_4725, -, aux_sym_5959, aux_sym_6145⟩ := pl i l h
  obtain ⟨m, o, φ, sp, hφ⟩ := aux_le_lem_7566 i D ι Y t _ l _ _ _ M k s aux_sym_9054 h_step_42661 ex ⟨aux_sym_7635.1, aux_sym_7635.2.1, aux_lem_9774 aux_sym_7635.2.2 (by omega)⟩ aux_sym_4725 M0 (by omega) (ok i l h)
    fun H φ ι' s B' j l' a b d e f h => (aux_sym_6145 H φ ι' s B' j l' a b d e f h).imp fun _ => .imp_left (le_trans' (by gcongr <;> omega))
  have aux_sym_3541 := aux_sym_647 1 (by omega) _ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  refine ⟨m, φ, le_trans (by exact_mod_cast o.trans (by rw [one_mul]; gcongr; omega)) aux_sym_3541, sp, fun y f s' => ?_⟩
  obtain ⟨n1, j, a⟩ := aux_lem_14284 i l h y f s'
  refine ⟨pow_ne_zero _ n1, aux_lem_8397 (hφ T y f s') 1 aux_sym_3541 (Function.ne_iff.2 ⟨none, pow_ne_zero _ n1⟩) ?_, fun γ m => ?_⟩
  · rintro (_ | j')
    exacts [⟨.inl j, (congrArg (· ^ k) a).trans (pow_one _).symm⟩, ⟨.inr j', (pow_one _).symm⟩]
  obtain ⟨ψ, is⟩ := aux_sym_5959 γ (aux_sym_2187 m) T y f s'.1
  have h' := aux_lem_31219 A.aux_decl_187 aux_sym_9570 s (aux_sym_2187 m) h
  have f' := (aux_mem_lem_43 (aux_sym_2187 m) ⟨s'.1.1, f⟩).2
  obtain ⟨aux_sym_6544, j', a'⟩ := aux_lem_14284 i _ h' _ f' (aux_lem_17380 (aux_sym_2187 m) s')
  exact aux_lem_8397 (aux_sym_6453 i i _ _ γ T y ψ h h' (aux_sym_2187 m) f f' s' is) k aux_sym_3929 (Function.ne_iff.2 ⟨0, pow_ne_zero _ aux_sym_6544⟩) (Fin.forall_fin_two.2
    ⟨⟨.inl j', congrArg (· ^ k) a'⟩, .inr j, (congrArg₂ (· * · ^ k) (pow_mul _ _ _) a).trans (mul_pow _ _ _).symm⟩)
omit C in
theorem aux_lem_23075 (cn : auxDef_10560) (mu : AuxNs1692) (aux_sym_9570 : auxDef_4023) (aux_sym_10290 : AuxNs2844) (aux_sym_1543 : AuxNs4903) (aux_sym_8848 : AuxNs877) (aux_sym_8693 : aux_sym_6671.aux_sym_7303.AuxNs3599) (aux_sym_5342 : aux_sym_6671.aux_sym_7303.AuxNs1319) (aux_sym_5355 : aux_sym_6671.aux_sym_7303.AuxNs6537)
    (inr : aux_sym_6671.aux_sym_7303.AuxNs6267) : aux_sym_6671.aux_sym_7303.AuxNs2447 := fun D₀ y₀ t₀ cr n => by
  obtain ⟨W, aux_sym_10290⟩ := aux_sym_10290 D₀ y₀ t₀ cr
  obtain ⟨c, q, η, aux_sym_5940, aux_sym_10290⟩ := aux_sym_10290 n
  obtain ⟨_, _, _, _, _, _, C⟩ := cr
  choose w _ aux_sym_6643 h using fun g => (aux_le_lem_8401 W aux_sym_5739 aux_sym_4477 aux_sym_4363 C.cut n cn mu aux_sym_9570 aux_sym_1543 aux_sym_8848 aux_sym_8693 aux_sym_5342 aux_sym_5355 inr c g q).ex
  choose e _ h using fun g => (h g).ex
  have p := Finset.prod_pos fun g (_ : g ∈ Finset.range (c + 1)) => aux_sym_6643 g
  refine ⟨(∏ g ∈ Finset.range (c + 1), w g + 1 + 2) * ∑ g ∈ Finset.range (c + 1), e g, .intro (∏ g ∈ Finset.range (c + 1), w g, η)
    (b := show aux_sym_4729.aux_sym_10314.aux_sym_6738 _ ((aux_sym_4729.aux_sym_10314.aux_sym_10453 (∏ g ∈ Finset.range (c + 1), w g)).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_9554 η)) _ from inferInstance) ⟨⟨p, aux_sym_5940⟩,
    fun D ι X t s aux_sym_9054 aux_sym_10091 ex M k B T M0 aux_sym_7414 => ?_⟩⟩
  obtain ⟨g, gc, α, r, τ, aux_sym_3546, pl⟩ := aux_sym_10290 D ι X t B s aux_sym_9054 aux_sym_10091 ex
  replace gc := Finset.mem_range_succ_iff.2 gc
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem w gc
  have l : u ≤ ∏ g ∈ Finset.range (c + 1), w g := Nat.le_of_dvd p (Dvd.intro_left _ hu.symm)
  have := aux_decl_53 (x := u * k) (t := X + M + k + B + T) (by
    rw [pow_succ]; exact Nat.mul_le_mul (l.trans (aux_le_lem_10351 _ _)) (by omega)) (Nat.zero_le _) le_rfl (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) gc))
  refine (congrArg (fun a => ∃ F, AuxStruct302 D _ t η _ B T a _ F) ((congrArg (· * k) hu).trans (mul_assoc _ _ _))).mpr
    (h g η D ι X t B α r τ M (u * k) T s aux_sym_9054 aux_sym_10091 ex M0 aux_sym_7414 aux_sym_3546 pl _ (le_trans ?_ (this.trans_eq (by push_cast; rfl))))
  exact_mod_cast Nat.pow_le_pow_left (by omega) _
end aux_sym_6671.aux_sym_6529.Ab.H
