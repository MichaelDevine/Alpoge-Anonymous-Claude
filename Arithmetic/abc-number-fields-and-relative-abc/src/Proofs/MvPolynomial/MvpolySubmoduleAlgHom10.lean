module
public import Proofs.WittVector.WittMvpolySubmodule2
public import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittMvpolySubmodule54

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def aux_sym_240 : AuxStruct4 K (auxDef_2553 2 (m + 1)) →ₐ[K] AuxStruct4 K (auxDef_13604 (m + 1)) :=
  ev K _ ![aux_sym_3790 p (auxDef_13604 (m + 1)) K 0, aux_sym_3790 p (auxDef_13604 (m + 1)) K 1]

def submoduleIInfDef_4 (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (AuxStruct4 K (auxDef_13604 (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, submoduleComapDef _ K (wittDef_21 p K (sig v e z)) (aux_sym_5845 aux_sym_62) θ

def submoduleFinsetIInfDef (v : Fin 3) (θ : ℝ) : Submodule K (AuxStruct4 K (auxDef_13604 (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, submoduleComapDef _ K (wittDef_21 p K (auxDef_9556 v z)) (aux_sym_5845 Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem aux_eq_lem_6075 : aux_sym_240 p K m = ev K _ fun k => aux_sym_3790 p (auxDef_13604 (m + 1)) K (AuxNs2270.aux_sym_1303 k) := by
  rw [aux_sym_240]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem aux_mem_lem_1190 {ω : Fin 7 → ℝ} {γ : ℝ} {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} (h : P ∈ submoduleDef_45 p _ K ![ω 0, ω 1] γ) :
    aux_sym_240 p K m P ∈ submoduleDef_45 p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (AuxNs2270.aux_sym_1303 k) := by funext k; fin_cases k <;> rfl
  rw [aux_eq_lem_6075, AuxNs2270.aux_lem_6972 (AuxNs2270.aux_eq_lem_9719 (m + 1))]
  exact AuxNs2270.aux_mem_lem_1915 _ (hω ▸ h)

theorem aux_mem_lem_168 [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    {R : AuxStruct4 K (auxDef_13604 (m + 1))} (hP : P ∈ submoduleComapIInfDef_2 p K m v e g₀) (hδ : P ∈ submoduleDef_45 p _ K 1 δ) (hR : R ∈ submoduleDef_45 p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    aux_sym_240 p K m P * R ∈ (submoduleIInfDef_4 p K m v e θ ⊓ aux_sym_8139 p _ K N) ⊔ (submoduleDef_80 p _ K (aux_sym_5845 {6}) g ⊓ aux_sym_8139 p _ K N) := by
  rw [aux_eq_lem_6075, AuxNs2270.sum_eq_lem_513 v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have aux_sym_8921 := AuxNs2270.aux_mem_lem_1460 (aux_sym_3570 (AuxNs2270.aux_mem_lem_345 v e hδ I) hR) hN
  by_cases hI : θ < aux_sym_377 p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, aux_sym_8921⟩
    rw [mul_comm (AuxNs2270.aux_sym_10603 K m v _), mul_assoc]
    exact aux_mem_lem_796 (AuxNs2270.aux_le_lem_303 _) (AuxNs2270.aux_mem_lem_547 v e z hI) _
  ·
    obtain ⟨B, hB⟩ := AuxNs2270.aux_lem_11930 v (aux_iff_lem_488.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * aux_sym_377 p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * aux_sym_377 p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * aux_sym_377 p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at aux_sym_8921 ⊢
    exact AuxNs2270.split v e hk aux_sym_8921

end aux_sym_4249.AuxNs4096.aux_sym_9450
