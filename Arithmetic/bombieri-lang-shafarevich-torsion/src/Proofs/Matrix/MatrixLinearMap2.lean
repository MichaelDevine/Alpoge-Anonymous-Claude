import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.LinearMap.LinearMapLogFinsetLe
set_option autoImplicit false

open aux_sym_3085 Matrix in
theorem aux_sym_3085.P.aux_sym_8081 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (hk : aux_sym_3085.aux_sym_7685) (aux_sym_6360 : aux_sym_3085.auxDef_1208) (aux_sym_9136 : aux_sym_3085.auxDef_6409) : aux_sym_3085.auxDef_3802 := by
  classical
  intro ι T D _ _ _ k R β x ξ τ M H ⟨u, r, F, G, hH, nz, hy⟩
  have c0 : 0 ≤ ht (co F G) := (hk _ _ (co F G) (co F G)).1
  refine ⟨c0.trans hH, fun m a => ?_⟩
  obtain ⟨Δ, h_step_1397, -, hΔ⟩ := aux_sym_9136 ι ι (Fin r) R 4 β F G (by have := M.le.1; omega) nz
  obtain ⟨o, n, t, n0, nR, h1, h2⟩ := M.tor.aux_sym_5070
  have l1 : n ≤ aux_sym_8248 2 R := nR.trans ((Nat.le_add_right _ _).trans (aux_sym_7488.2.1 2 R))
  have aux_sym_1247 : aux_sym_8248 2 R ≤ aux_sym_8248 3 R := aux_sym_7488.1 2 3 R R (by omega) le_rfl
  generalize aux_sym_8248 2 R = N at hΔ l1 aux_sym_1247
  generalize aux_sym_8248 3 R = N' at aux_sym_1247 ⊢
  obtain ⟨l, hl⟩ : ∃ l, u (Pi.single o 1) l ≠ 0 := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff u).2 fun e => by simpa using congrFun e o)
  have aux_sym_6847 : co F G ≠ 0 := fun e => one_ne_zero (congrFun e none)
  refine AuxNs3319.aux_sym_373 n0 l1 aux_sym_1247 c0 hH (aux_sym_6360 _ _ _ _ (co F G) (co F G) (Δ * (n * u (Pi.single o 1) l) ^ 3) 3 N (n ^ 3 * N)
    (mul_ne_zero h_step_1397 (pow_ne_zero 3 (mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') hl))) aux_sym_6847 aux_sym_6847 (mul_pos (pow_pos n0 3) (n0.trans_le l1)) fun v => ?_)
  have m0 : ∀ {α : Type} (y : α → Q), 0 ≤ aux_sym_225 v y := fun y => Real.iSup_nonneg fun _ => v.nonneg _
  have aux_sym_6643 : ∀ C, 0 ≤ wt v C := fun C => by unfold wt; split_ifs <;> positivity
  have aux_sym_5737 : 0 ≤ wt v N * aux_sym_225 v (co F G) ^ N := mul_nonneg (aux_sym_6643 N) (pow_nonneg (m0 _) N)
  have aux_sym_5336 := AuxNs3319.aux_sym_1032 (fun b => aux_sym_225 v (u (ξ b))) (v Δ) _ (fun _ => m0 _) (v.nonneg Δ) aux_sym_5737
    (fun b => ((M.tor.fin b).image fun y => aux_sym_225 v (u y)).subset (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩)) fun b => by
      by_cases e : u (ξ b) = 0
      · have : aux_sym_225 v (u (ξ b)) = 0 := by rw [e]; simp [aux_sym_225]
        show v Δ * aux_sym_225 v (u (ξ b)) ^ 4 ≤ _
        rw [this, zero_pow (by norm_num),     mul_zero]
        exact mul_nonneg aux_sym_5737 (m0 _)
      · have := (hΔ v).2 _ e (hy b).1
        rwa [(hy b).2] at this
  have aux_sym_3055 : wt v (n ^ 3 * N) = wt v n ^ 3 * wt v N := by unfold wt; split_ifs <;> simp
  have c1 : 1 ≤ aux_sym_225 v (co F G) := Finite.le_ciSup_of_le none (map_one v).ge
  have aux_sym_4170 : 0 ≤ wt v n ^ 3 * (wt v N * aux_sym_225 v (co F G) ^ N) := mul_nonneg (pow_nonneg (aux_sym_6643 n) 3) aux_sym_5737
  rw [aux_sym_3055, mul_assoc (wt v n ^ 3)]
  refine le_trans (AuxNs3319.aux_lem_171 v _ _ _ aux_sym_4170 fun p => ?_) (le_mul_of_one_le_right aux_sym_4170 c1)
  obtain ⟨b, h_step_10285, h_step_48321, e⟩ := h1 (a p.1) p.2
  obtain ⟨ζ, hζ, e1, e2⟩ := h2 b
  show _ * v (ξ (a p.1) p.2) ^ 3 ≤ _
  rw [e, map_mul v h_step_10285, AuxNs3319.aux_sym_196 v h_step_48321, one_mul]
  have := AuxNs3319.aux_sym_62 v n0 u o l (fun j => ξ (b + t j)) ζ (ξ b o) Δ _ hζ e1 e2 fun j => aux_sym_5336 (b + t j)
  first | exact this | (unfold wt; convert this)
