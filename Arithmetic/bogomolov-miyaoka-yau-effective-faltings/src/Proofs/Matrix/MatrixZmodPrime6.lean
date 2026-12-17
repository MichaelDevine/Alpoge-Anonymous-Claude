import Proofs.WittVector.WittZmodPrime2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

private theorem of_prime_lem_39 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    AuxNs2909 (fun ω b => zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 b ω) := by
  have h := aux_sym_1256.AuxNs2909.comp (aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p o) 2)
    (aux_sym_1256.aux_lem_18682 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodDef_166, Equiv.arrowCongr, aux_sym_1256.aux_sym_53] <;> rfl

theorem aux_lem_23246 : auxDef_1200 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have aux_sym_10764 : ((X.aux_sym_3472 0).map hφ).up = S.G (aux_sym_9676 U) (o + 1) (o + 1) (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) := by
    show aux_sym_2222 hφ (X.aux_sym_3472 0).up = _
    rw [X.aux_eq_lem_12524, zero_smul, add_zero]
    refine (hX _ (.inl (aux_lem_21026 _ _))).trans ?_
    rw [S.aux_eq_lem_9022 (aux_lem_21026 _ _), S.aux_eq_lem_15536 ok.pf aux_lem_29658 le_rfl]
  rw [aux_sym_10764]
  have hE : AuxNs2909 fun ω (_ : Unit) => aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) ω :=
    aux_sym_1256.AuxNs2909.comp (aux_lem_10788 aux_lem_29658) (aux_sym_1256.aux_lem_18682 (Equiv.funUnique Unit _).symm)
  have h_step_18435 : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 β ω) =
      fun _ => aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) := by
    funext α ω
    simp [zmodDef_166]
  have hframe : AuxNs564 (1 : Matrix Unit Unit (AuxNs265 p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have aux_sym_3375 := hξ.2.pull (A := Unit) (σ := Unit)
    (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (of_prime_lem_39 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun h_step_18435 α) ω]; exact hE) hframe
  have aux_sym_10077 : (1 : Matrix Unit Unit (AuxNs265 p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → AuxNs265 p) = matrixDef_132 0 := by
    ext _ b
    cases b <;> simp [matrixDef_132]
  have hbase : ξ (fun _ : Unit => aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (1 : Matrix Unit Unit (AuxNs265 p)) (Pi.single ((), Fin.last o) 1) =
      S.G (aux_sym_9676 U) (o + 1) (o + 1) (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.aux_lem_3686 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → aux_sym_1797 → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (AuxNs265 p)) (Pi.single ((), Fin.last o) 1)) h_step_18435.symm).trans (aux_sym_3375.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (AuxNs265 p) =>
    ξ (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0) w (Pi.single ((), Fin.last o) 1)) aux_sym_10077

end aux_sym_5167.aux_sym_10058.AuxNs4129
