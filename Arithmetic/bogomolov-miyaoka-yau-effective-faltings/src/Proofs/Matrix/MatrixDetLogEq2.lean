import Proofs.Matrix.MatrixDetFinset12

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs2531

open AuxNs6225 AuxNs6225.AuxStruct29 MatrixDetNs31
open AuxNs6225.aux_sym_170 (detISupProdDef auxDef_245 aux_sym_10587)

variable {P : Type} [AuxNs32 P] {V : P → Type} (al : aux_decl_1014) (aux_sym_1403 : aux_decl_504) (tr : aux_decl_838) (mm : matrixDef_182)
  {S : P → AuxNs38}

theorem aux_eq_lem_1084 (T : AuxNs38) :
    sz T = T.g + T.n₀ + T.n₁ + T.A + T.m + T.s + T.r + T.M + T.M' + T.M₁ + T.L + T.L' + T.L₁ := rfl

section

variable (hS : AuxNs5212 S)
include hS

theorem aux_decl_35 : AuxNs5212 fun π => (S π).g := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega
theorem aux_lem_16163 : AuxNs5212 fun π => (S π).n₀ := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega
theorem aux_lem_16650 : AuxNs5212 fun π => (S π).n₁ := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega
theorem aux_sym_6470 : AuxNs5212 fun π => (S π).A := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega
theorem aux_decl_176 : AuxNs5212 fun π => (S π).m := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega
theorem aux_sym_7758 : AuxNs5212 fun π => (S π).s := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega
theorem aux_sym_1141 : AuxNs5212 fun π => (S π).r := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega
theorem aux_sym_4872 : AuxNs5212 fun π => (S π).M := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega
theorem aux_lem_21517 : AuxNs5212 fun π => (S π).M' := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega
theorem aux_lem_31549 : AuxNs5212 fun π => (S π).M₁ := hS.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega

theorem aux_lem_7863 {w : P → ℕ} (hw : AuxNs5212 w) : AuxNs5212 fun π => dim (S π).g (w π) := ((AuxNs5212.const 2).mul hw).aux_sym_60.mul (aux_decl_35 hS).aux_sym_60
theorem aux_lem_33287 : AuxNs5212 fun π => 2 * (S π).n₀ + (S π).n₁ - 1 := (((AuxNs5212.const 2).mul (aux_lem_16163 hS)).add (aux_lem_16650 hS)).aux_sym_60
theorem aux_lem_25817 : AuxNs5212 fun π => 2 * (S π).n₀ + (S π).n₁ + 1 :=
  (((AuxNs5212.const 2).mul (aux_lem_16163 hS)).add (aux_lem_16650 hS)).add (.const 1)

theorem aux_lem_27433 : AuxNs1384 fun π => AuxNs6542 (S π) :=
  ((AuxNs1384.fin (aux_lem_7863 hS (aux_lem_16163 hS))).aux_decl_100 ((AuxNs1384.fin (aux_lem_7863 hS (aux_lem_16163 hS))).aux_decl_100 (AuxNs1384.fin (aux_lem_7863 hS (aux_lem_16650 hS))))).aux_sym_39
    (((AuxNs1384.fin (aux_lem_7863 hS (.const 2))).aux_decl_100 (AuxNs1384.fin (aux_lem_7863 hS (aux_lem_33287 hS)))).aux_sym_39 (AuxNs1384.fin (aux_lem_7863 hS (aux_lem_25817 hS))))

theorem aux_lem_13705 : AuxNs1384 fun π => auxDef_12348 (S π) :=
  (AuxNs1384.fin (aux_lem_7863 hS (.const 2))).aux_sym_39 ((AuxNs1384.fin (aux_lem_7863 hS (aux_lem_33287 hS))).aux_decl_100
    (((AuxNs1384.fin (aux_lem_7863 hS (aux_lem_25817 hS))).aux_lem_54 (aux_lem_27433 hS)).aux_decl_100 (AuxNs1384.fin (aux_lem_7863 hS (aux_lem_25817 hS)))))

end

variable (z : ∀ π, AuxNs204 (V π) (S π)) (ν : P → ℕ)

include al

theorem aux_lem_32281 (i : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) (t : ∀ π, AuxNs6542 (S π)) :
    aux_sym_9507 V fun π τ => ((z π).map τ.φ).aux_sym_1281 (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).aux_sym_1281 (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ _ t =>
    al.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).aux_sym_1281 (ν (ρ π)) (i (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ t => ?_) fun _ _ ρ' _ t => ?_
  all_goals simp only [AuxNs204.aux_sym_1281, AuxNs204.map, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.map_apply]
  · exact al.mul (al.sub (al.mul (al.atom _) (al.atom _)) (al.mul (al.atom _) (al.atom _))) (al.atom _)
  · exact aux_lem_13049 al _ (al.mul (al.atom _) (al.atom _)) al.zero
  · exact al.mul (al.atom _) (al.atom _)

theorem aux_lem_1218 (hS : AuxNs5212 S) (i : ∀ π, Fin (dim (S π).g 2)) (t : ∀ π, auxDef_12348 (S π)) :
    aux_sym_9507 V fun π τ => ((z π).map τ.φ).auxDef_10440 (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).auxDef_10440 (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ hρ t => ?_
  all_goals simp only [AuxNs204.auxDef_10440, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
  · exact aux_lem_13049 al _ al.one al.zero
  · exact al.det ((aux_lem_7863 hS (aux_lem_25817 hS)).comp hρ) fun _ _ ρ' _ j => of_matrix_lem_183 al
      (fun π τ => (((z (ρ (ρ' π))).map τ.φ).aux_sym_1281 (ν (ρ (ρ' π)))).submatrix id (t (ρ' π)).2.1) _ _ _ _
      (aux_lem_32281 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (t (ρ' π)).2.1 (j π).2)
      (al.mul (al.atom fun π => (z (ρ (ρ' π))).A (i (ρ (ρ' π))) ((S (ρ (ρ' π))).σ (j π).1))
        (al.atom fun π => (z (ρ (ρ' π))).D (t (ρ' π)).1 ((S (ρ (ρ' π))).σ (j π).1)))

theorem aux_lem_9437 (hS : AuxNs5212 S) (t : ∀ π, AuxNs6542 (S π)) (j : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) :
    aux_sym_9507 V fun π τ => ((z π).map τ.φ).aux_sym_271 (ν π) (t π) (j π) := by
  simp only [AuxNs204.aux_sym_271]
  exact al.div (al.det (aux_lem_7863 hS (aux_lem_25817 hS)) fun _ _ ρ _ l => of_matrix_lem_328 al
      (fun π τ => ((z (ρ π)).map τ.φ).E.submatrix id (S (ρ π)).σ) _ _ _ _
      (al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))
      (aux_lem_32281 al (fun π => z (ρ π)) (fun π => ν (ρ π)) (fun π => (l π).2) fun π => t (ρ π)))
    (al.det (aux_lem_7863 hS (aux_lem_25817 hS)) fun _ _ ρ _ l => al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))

include aux_sym_1403

theorem aux_lem_1753 (m : P → ℕ → ℕ) (j : P → ℕ) (hm : AuxNs5212 fun π => m π (j π)) (t : ∀ π, AuxNs6542 (S π)) :
    aux_sym_87 V fun π τ => ((z π).map τ.φ).aux_sym_7415 τ.v (m π) (j π) (t π) :=
  aux_sym_1403.elim (f := fun π τ t => ((z π).map τ.φ).aux_sym_7415 τ.v (m π) (j π) t) t
    (fun _ _ ρ hρ _ => aux_sym_1403.inv (aux_sym_1403.pow (aux_sym_1403.atom (al.atom fun π => (z (ρ π)).q)) (hm.comp hρ))) fun _ _ ρ _ t =>
    aux_sym_1403.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).aux_sym_7415 τ.v (m (ρ π)) (j (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ _ => aux_sym_1403.inv (aux_sym_1403.atom (al.atom fun π => (z (ρ (ρ' π))).q))) fun _ _ _ _ _ => aux_sym_1403.zero

include tr in
theorem aux_lem_17181 (hS : AuxNs5212 S) (m : P → ℕ → ℕ) {c : P → ℕ} (hc : AuxNs5212 c) (hm : ∀ π j, m π j ≤ c π) :
    AuxNs3956 V fun π τ => ((z π).map τ.φ).aux_sym_8070 τ.v (ν π) (m π) :=
  tr.log (aux_sym_1403.max aux_sym_1403.one (aux_sym_1403.many
    (I := fun π => AuxNs6542 (S π) × {j : Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1)) // j.1 < ν π})
    (f := fun π τ x => τ.v (((z π).map τ.φ).aux_sym_271 (ν π) x.1 x.2) * ((z π).map τ.φ).aux_sym_7415 τ.v (m π) x.2.1 x.1)
    ((aux_lem_27433 hS).aux_decl_100 ((AuxNs1384.fin (aux_lem_7863 hS (aux_lem_25817 hS))).aux_lem_231 _)) fun _ _ ρ hρ x => aux_sym_1403.mul
      (aux_sym_1403.atom (aux_lem_9437 al (fun π => z (ρ π)) (fun π => ν (ρ π)) (hS.comp hρ) (fun π => (x π).1) fun π => (x π).2))
      (aux_lem_1753 al aux_sym_1403 (fun π => z (ρ π)) (fun π => m (ρ π)) (fun π => (x π).2.1)
        ((hc.comp hρ).aux_sym_224 fun _ => hm _ _) fun π => (x π).1)).1)

include mm

theorem aux_lem_7777 (hS : AuxNs5212 S) (t : ∀ π, auxDef_12348 (S π)) : aux_sym_87 V fun π τ => ((z π).map τ.φ).auxDef_9817 τ.v (ν π) (t π) :=
  aux_sym_1403.elim (f := fun π τ t => ((z π).map τ.φ).auxDef_9817 τ.v (ν π) t) t (fun _ _ _ _ _ => aux_sym_1403.one) fun _ _ ρ hρ _ =>
    aux_sym_1403.inv (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).aux_sym_1281 (ν (ρ π))) (fun _ _ => 1)
      ((aux_lem_7863 hS (aux_lem_25817 hS)).comp hρ) (aux_lem_27433 (hS.comp hρ)) (fun _ _ ρ' _ j =>
        aux_lem_32281 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (j π).2)
      fun _ _ _ _ _ => aux_sym_1403.one).1

include tr

theorem aux_lem_13726 (hS : AuxNs5212 S) : AuxNs3956 V fun π τ => ((z π).map τ.φ).aux_sym_153 τ.v (ν π) :=
  tr.log (aux_sym_1403.max aux_sym_1403.one (aux_sym_1403.many (f := fun π τ a => aux_sym_10587 τ.v (((z π).map τ.φ).auxDef_10440 (ν π))
    (((z π).map τ.φ).auxDef_9817 τ.v (ν π)) (((z π).map τ.φ).p a)) (AuxNs1384.fin (aux_sym_1141 hS)) fun _ _ ρ hρ a =>
      (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).auxDef_10440 (ν (ρ π))) (fun π τ => ((z (ρ π)).map τ.φ).auxDef_9817 τ.v (ν (ρ π)))
        ((aux_lem_7863 hS (.const 2)).comp hρ) (aux_lem_13705 (hS.comp hρ))
        (fun _ _ ρ' h_step_39170 j => aux_lem_1218 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (hS.comp (hρ.comp h_step_39170))
          (fun π => (j π).1) fun π => (j π).2)
        fun _ _ ρ' h_step_39170 j => aux_lem_7777 al aux_sym_1403 mm (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π)))
          (hS.comp (hρ.comp h_step_39170)) j).2.2 (fun π τ => ((z (ρ π)).map τ.φ).p (a π))
        ⟨AuxNs1384.fin ((aux_lem_7863 hS (.const 2)).comp hρ),
          al.atom fun p : Σ π, Fin (dim (S (ρ π)).g 2) => (z (ρ p.1)).p (a p.1) p.2⟩).1)

end aux_sym_5167.aux_sym_7037.AuxNs2531
