import Proofs.WittVector.WittZmodPrime2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p o : ℕ}

private theorem aux_lem_24697 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    AuxNs2909 (fun ω b => zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 b ω) := by
  have h := (aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p o) 2).comp
    (aux_sym_1256.aux_lem_18682 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodDef_166, aux_sym_1256.aux_sym_53, Equiv.arrowCongr, finTwoEquiv]

private theorem sum_lem_78 (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => aux_sym_4243 ι (aux_sym_253 k.toNat : aux_sym_7019 p o)) false
      (aux_sym_4243 ι (∑ k : Bool, (if k then z else 1) • aux_sym_253 k.toNat : aux_sym_7019 p o)) =
      zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, aux_sym_4243, aux_sym_1256.aux_lem_32335, aux_sym_1256.aux_eq_lem_4425]
  cases b <;> simp [zmodDef_166, add_comm]

private theorem aux_lem_17328 (z : ZMod (p ^ (o + 1))) :
    aux_decl_292 (aux_sym_253 0 + z • aux_sym_253 1 : aux_sym_7019 p o) (o + 1) = aux_sym_251 (∑ k : Bool, (if k then z else 1) • aux_sym_253 k.toNat : aux_sym_7019 p o) := by
  simp [aux_decl_292, aux_sym_251, add_comm]

theorem aux_lem_21548 : auxDef_914 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨aux_lem_24697 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, aux_sym_9054⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.aux_sym_3472 z).map hφ := by
    refine AuxNs5727.ext ?_ ?_
    · rw [up]
      change _ = aux_sym_2222 hφ (X.aux_sym_3472 z).up
      rw [AuxNs2134.aux_eq_lem_12524, aux_sym_2222, val _ (.inl (aux_lem_21026 _ _)), aux_lem_17328]
      rfl
    · rw [aux_sym_9054]
      change _ = aux_sym_2222 hφ (X.aux_sym_3472 z).aux_sym_9054
      rw [AuxNs2134.eq_of_zmod_lem_60, aux_sym_2222, val _ (.inr (aux_lem_33376 _ _))]
      rfl
  rw [← hNX, ← sum_lem_78 ι z]
  exact hN

end aux_sym_5167.aux_sym_10058.AuxNs4129
