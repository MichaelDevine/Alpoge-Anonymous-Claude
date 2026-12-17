import Proofs.General.AuxLemmas1497

set_option autoImplicit false

namespace AuxNs893
open aux_sym_2832

def AuxNs873 (k g : ℕ) (P : ℕ → Prop) : Prop := ∀ M, AuxNs34 k g M → P M
def auxDef_7922 (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), AuxNs462 g r M 𝔲 → Prop) : Prop :=
  ∀ g, AuxNs873 k g fun M => ∀ r 𝔲 D, P g r M 𝔲 D

variable {k g : ℕ} {P Q : ℕ → Prop}
theorem AuxNs873.aux_decl_400 (h : AuxNs873 k g P) (h' : AuxNs873 k g Q) : AuxNs873 k g fun M => P M ∧ Q M := fun M l => ⟨h M l, h' M l⟩
theorem AuxNs873.mono (h : AuxNs873 k g P) (h' : ∀ M, 0 < M → P M → Q M) : AuxNs873 k g Q := fun M l => h' M l.1 (h M l)
theorem AuxNs873.up (h : AuxNs873 k g P) : AuxNs873 (k + 1) g P := fun M l => h M (l.mono (Nat.le_succ k) le_rfl)
theorem AuxNs873.aux_decl_394 (h : AuxNs873 k (g + g) P) : AuxNs873 (k + 1) g P := fun M l => h M l.aux_decl_394

end AuxNs893

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open AuxNs893 (AuxNs873 auxDef_7922)

def auxDef_13305 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs873 aux_sym_6518 g fun M => ∃ c 𝒯, aux_sym_8606 g M c 𝒯

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open AuxNs893 (AuxNs873 auxDef_7922)

def auxDef_9830 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs873 aux_sym_6518 g fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (AuxNs462 g r M 𝔲)

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open AuxNs893 (AuxNs873 auxDef_7922)

def schemeFinrankDef_2 (aux_sym_6518 : ℕ) : Prop := auxDef_7922 aux_sym_6518 fun g r M 𝔲 D => F.Spec (aux_sym_10858 g r) D.θ D.aux_sym_1043 D.aux_sym_251 D.AuxStruct232 (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, aux_sym_7570 𝔥 T → aux_decl_215 g 𝔲 ≤ 𝔥 →
    F.dim (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) + Module.finrank ℚ 𝔲 = aux_sym_5355 𝔥 T

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open AuxNs893 (AuxNs873 auxDef_7922)

def mvpolyComplexFinsetDef_23 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs873 aux_sym_6518 g fun M => ∀ r (𝔮 𝔟 h_step_15204 : Lie (g + r)) aux_sym_2540 (a a' : aux_sym_3628 (g + r)), AuxNs386 𝔮 𝔟 h_step_15204 aux_sym_2540 → aux_sym_7570 𝔮 a →
  a' ∈ aux_sym_179 𝔟 a → aux_sym_7570 h_step_15204 a' →
    (∀ 𝔲 (D : AuxNs462 g r M 𝔲) (D₁ : AuxNs462 g r M aux_sym_2540), aux_decl_215 g 𝔲 ≤ 𝔟 → subfieldComplexDef_11 F.aux_sym_4014 (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (aux_sym_3063 g r M × aux_sym_3063 g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.aux_sym_4014) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ aux_sym_10858 g r, ∀ p' ∈ aux_sym_10858 g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ aux_sym_5353 g r M, ∃ γ' ∈ aux_sym_5353 g r M, aux_sym_7570 𝔮 (aux_sym_47 γ.1 p) ∧ aux_sym_7570 h_step_15204 (aux_sym_47 γ'.1 p') ∧ aux_sym_47 γ'.1 p' ∈ aux_sym_179 𝔟 (aux_sym_47 γ.1 p)

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open AuxNs893 (AuxNs873 auxDef_7922)

def complexDistDef_5 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs873 aux_sym_6518 g fun M => ∀ r (T : ℂ → aux_sym_3628 (g + r)) (c₀ : aux_sym_3063 g r M), complexDistDef_15 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, aux_sym_5787 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ aux_sym_179 𝔩 (T 0)) ∧
    ∀ a b, mvpolyComplexDistDef_12 a (aux_sym_6188 T) → mvpolyComplexDistDef_12 b (fun t => F.aux_sym_138 (co M) c₀ (T t)) → aux_sym_5355 𝔩 (T 0) + 1 ≤ a + b

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open AuxNs893 (AuxNs873 auxDef_7922)

def complexSumDef_44 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs873 aux_sym_6518 g fun M => ∀ r (W : Set (aux_sym_3628 (g + r))), F.auxDef_14139 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) W →
  ∃ (B : Set (aux_sym_3628 (g + r))) (h : aux_sym_3628 (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.aux_sym_4243 (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ aux_sym_1032 (aux_sym_5353 g r M) B) ∧
    (∀ T ∈ B, aux_sym_5787 𝔩 T ∧ B ⊆ aux_sym_179 𝔩 T ∧ ∀ h_step_24355, B ⊆ aux_sym_179 h_step_24355 T → 𝔩 ≤ h_step_24355) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → aux_sym_5458 (g + r)),
      (∀ i, γ i ∈ aux_sym_5353 g r M ∧ ∀ T ∈ B, aux_sym_47 (γ i).1 T ∈ B) ∧ ∀ Y, auxDef_2505 Y →
        A * Y - Y * A = ∑ i, c i • (aux_sym_345 (γ i).1 * Y * aux_sym_345 (γ i)⁻¹.1 - Y)

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open AuxNs893 (AuxNs873 auxDef_7922)

def complexDistDef_22 (aux_sym_6518 : ℕ) : Prop := auxDef_7922 aux_sym_6518 fun g r M 𝔲 D => ∀ V (Z : aux_sym_4509 g r M 𝔲) (T : ℂ → aux_sym_3628 (g + r)), F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V →
  complexDistDef_15 T → T 0 ∈ Z.AuxStruct4 → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, aux_sym_5787 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ aux_sym_179 𝔩 (T 0)) →
    mvpolyComplexDistDef_12 (1 + aux_sym_5355 (𝔩 ⊓ aux_sym_2974 𝔲 (T 0)) (T 0)) (aux_sym_6188 T)) → D.AuxNs156 V (T 0)

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open AuxNs893 (AuxNs873 auxDef_7922)

def auxDef_547 (aux_sym_6518 : ℕ) : Prop := auxDef_7922 aux_sym_6518 fun g r _ _ D => ∀ V, F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V → ∀ p ∈ aux_sym_10858 g r,
  (∀ p' ∈ aux_sym_10858 g r, aux_sym_5591 (D.θ p) (D.θ p') → D.aux_sym_251 p' = D.aux_sym_251 p ∧ (D.AuxNs156 V p' → D.AuxNs156 V p)) ∧
  ∀ γ, AuxNs3229 γ → F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_47 γ.1 '' V) ∧ D.aux_sym_251 (aux_sym_47 γ.1 p) = aux_sym_47 γ.1 '' D.aux_sym_251 p ∧
    (D.AuxNs156 (aux_sym_47 γ.1 '' V) (aux_sym_47 γ.1 p) → D.AuxNs156 V p)

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open AuxNs893 (AuxNs873 auxDef_7922)

def complexDistDef_10 (aux_sym_6518 : ℕ) : Prop := auxDef_7922 aux_sym_6518 fun g r _ 𝔲 D => ∀ V (T : ℂ → aux_sym_3628 (g + r)), F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V → complexDistDef_15 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → mvpolyComplexDistDef_12 1 (aux_sym_6188 T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ aux_sym_179 (aux_decl_215 g 𝔲) (T 0)) → D.AuxNs156 V (T 0)

end aux_sym_2832
end
end

section
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField Filter Topology IsDedekindDomain
open Real (posLog)
variable {g : ℕ}
open AuxNs893 (AuxNs873 auxDef_7922)

def sumProdDef_6 (aux_sym_6518 : ℕ) : Prop := auxDef_7922 aux_sym_6518 fun g r M 𝔲 D => (∀ T ∈ aux_sym_10858 g r, ∀ (k : AuxStruct297) (e : aux_sym_3063 g r M → ℤ), aux_sym_9820 M ∈ k →
    (∀ i, aux_sym_638 (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (aux_sym_7848 S) = 0) →
      ∏ j, aux_sym_2832.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ aux_sym_10858 g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (aux_sym_7848 S) = 0

end aux_sym_2832.aux_sym_7288
end
end

