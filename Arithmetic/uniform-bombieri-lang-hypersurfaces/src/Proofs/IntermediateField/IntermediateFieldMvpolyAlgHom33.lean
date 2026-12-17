import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.MvPolynomial.MvpolyIdealFinsetEq8
import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndepEq3
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs4003.Y
open MvPolynomial Set AuxNs2186.W AuxNs2186.Y AuxNs2186.AuxNs5879.W
open AuxNs5378 (AuxNs30 U)
open AuxNs5946 (aux_sym_7787)
theorem aux_lem_14728 (s : ℕ) : aux_sym_5701 20 6 s (aux_decl_53 s) :=
  have m : aux_sym_5701 20 2 s ((s + 1) ^ s) := .pow (.aux_decl_289 .aux_decl_256) .aux_decl_256
  show aux_sym_5701 20 6 s ((s + 1) ^ s * (s + 1) ^ s + s * s + s + 1) from .aux_decl_289 (.add (.add (.mul m m) (.mul .aux_decl_256 .aux_decl_256)) .aux_decl_256)
theorem aux_sym_4865 (z x : ℕ) : (U 30 ∘ fun n => U 9 (aux_sym_2532 19 (100 ^ 4) (n + z))) x ≤ aux_sym_2532 19 (101 ^ 4) (x + z) := by
  have a : aux_sym_5701 19 (100 ^ 4) (x + z) (aux_sym_2532 19 (100 ^ 4) (x + z)) := le_rfl
  rw [Function.comp_apply]
  exact (aux_sym_5701.aux_sym_387 (aux_sym_9453 30 _) (aux_sym_5701.aux_sym_387 (aux_sym_9453 9 _) a)).mono
theorem aux_sym_9559 (aux_sym_9531 : AuxNs2186.Y.auxDef_4192) (aux_sym_1320 : AuxNs2186.Y.auxDef_3619) (aux_sym_9765 : AuxNs2186.Y.mvpolyAevalEvalDef) (aux_sym_7269 : AuxNs5378.auxDef_10264) (aux_sym_3597 : AuxNs5378.aux_sym_1728) (sub : aux_sym_9017.auxDef_6731) (aux_sym_4751 : aux_sym_9017.auxDef_5391) : AuxNs2186.Y.mvpolyCoeffEvalDef_2 := by
  intro aux_sym_3308 wp
  obtain ⟨C₁, b₁, aux_sym_1320⟩ := aux_sym_1320 aux_sym_3308
  obtain ⟨C₂, b₂, aux_sym_9765⟩ := aux_sym_9765 aux_sym_3308 wp
  refine ⟨_, fun _ => le_rfl, fun s k _ _ _ N l t ht S ⟨T, d, hS⟩ ⟨e, dom⟩ => ?_⟩
  obtain ⟨n, hn, g, aux_sym_7642, hg⟩ := AuxNs2186.MvpolySubmoduleNs2.aux_sym_3750 T fun A m => (d A m).1
  obtain rfl : {x | ∀ i, eval x (g i) = 0} = S := Set.ext fun x => ⟨fun r => hS.ge (hg x r), fun r i => hS.le r _ (aux_sym_7642 i)⟩
  choose a am ha using fun i => coeff_sum_eq_of_mvpoly_lem_49 (d _ (aux_sym_7642 i)).1
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra aux_sym_7787 k := (IsAlgClosed.lift (R := ℚ) (S := aux_sym_7787) (M := k)).toRingHom.toAlgebra
  obtain ⟨K, _, _, _, _, _, _, -⟩ := aux_sym_7269 aux_sym_7787 k
  have p : (s + 1) ^ N ≤ (s + 1) ^ s := Nat.pow_le_pow_right s.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have aux_sym_838 := Nat.le_mul_self ((s + 1) ^ s)
  have aux_sym_2364 := Nat.mul_le_mul_right s l
  have aux_sym_6886 (i : Fin n) : AuxNs30 (aux_decl_53 s) (map (Int.castRingHom aux_sym_7787) (aux_sym_3790 N s i)) :=
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((mvpoly_le_lem_269 i).trans (by unfold aux_decl_53; omega)), fun m => by
      rw [coeff_map]
      exact AuxNs5378.aux_lem_14828 ((coeff_le_lem_7 i m).trans_lt (by unfold aux_decl_53; omega))⟩
  have cd : Fintype.card (Fin n × (Fin N → Fin (s + 1))) + N + 1 ≤ aux_decl_53 s := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold aux_decl_53
    omega
  have ev (E : Type) [Field E] [Algebra k E] [Algebra aux_sym_7787 E] (i x) :
      aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k E (a q.1 q.2)) x) (map (Int.castRingHom aux_sym_7787) (aux_sym_3790 N s i)) = aeval x (g i) := by
    rw [ha i, aux_eq_lem_9305]
    simp
  have mem (q : Fin n × (Fin N → Fin (s + 1))) : a q.1 q.2 ∈ IntermediateField.adjoin ℚ t := (am _ _).elim fun α r => r ▸ (d _ (aux_sym_7642 _)).2 α
  have aux_sym_7073 (E : Type) [Field E] [Algebra k E] [Algebra aux_sym_7787 E] : aux_sym_304 (range fun i : Fin n => map (Int.castRingHom aux_sym_7787) (aux_sym_3790 N s i)) (fun q => algebraMap k E (a q.1 q.2)) = {x | ∀ i, aeval x (g i) = 0} :=
    Set.ext fun x => forall_mem_range.trans (forall_congr' fun i => by rw [ev])
  obtain ⟨m, hm, η, aux_sym_10448, gp⟩ := aux_sym_9531 K _ (fun n => U 9 (aux_sym_2532 19 (100 ^ 4) (n + aux_decl_53 s))) (fun _ _ h => AuxNs5378.aux_sym_2393 le_rfl (aux_le_lem_2605 le_rfl le_rfl (Nat.add_le_add_right h _)))
    (fun n => ((Nat.le_add_right n _).trans aux_le_lem_440).trans (AuxNs5378.aux_le_lem_2112 _ _)) fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k K (a q.1 q.2)
  have aux_sym_5665 : ∀ A ∈ range fun i : Fin n => map (Int.castRingHom aux_sym_7787) (aux_sym_3790 N s i), AuxNs30 (m + aux_decl_53 s) A := forall_mem_range.2 fun i => (aux_sym_6886 i).mono (Nat.le_add_left _ _)
  replace aux_sym_10448 := aux_sym_10448.mono (Nat.le_add_right m (aux_decl_53 s))
  obtain ⟨r, hr, P, aux_sym_5409, ⟨x, aux_sym_8863, xz⟩, aux_sym_7754⟩ := aux_sym_9765 (m + aux_decl_53 s) K _ N _ η (by omega) aux_sym_5665 aux_sym_10448 (aux_sym_1320 (m + aux_decl_53 s) K _ N _ _ (by omega) aux_sym_5665 η aux_sym_10448
    (gp.aux_sym_19 (((b₁ _).trans (aux_le_lem_2605 (by omega) (by norm_num) le_rfl)).trans (AuxNs5378.aux_le_lem_2112 _ _)))
    ⟨e, (congrArg (aux_sym_9017.AuxStruct27.AuxNs4911 e) (aux_sym_7073 K)).mpr (aux_sym_10091 sub aux_sym_4751 dom)⟩)
  have c₂ : aux_sym_5701 19 (100 ^ 3) (m + aux_decl_53 s) (C₂ (m + aux_decl_53 s)) := b₂ _
  have c₁ : aux_sym_5701 19 (100 ^ 3) (m + aux_decl_53 s) N := .aux_decl_256
  have c₀ : aux_sym_5701 19 (100 ^ 3 + 1) (m + aux_decl_53 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1)))) := .aux_decl_256
  have c₃ : aux_sym_5701 19 (100 ^ 4) (m + aux_decl_53 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1))) + r * N + 1) := (aux_sym_5701.aux_decl_289 (b := 1) (c₀.add (aux_sym_5701.mul (hr.trans c₂) c₁))).mono
  have c₄ : aux_sym_5701 19 (100 ^ 4) (m + aux_decl_53 s) (C₂ (m + aux_decl_53 s)) := c₂.mono
  have h_step_17870 : aux_sym_5701 20 6 s (101 ^ 4) := .pow .aux_sym_373 .aux_sym_373
  have c₆ : aux_sym_5701 20 10 s (100 ^ 3) := .pow .aux_sym_373 .aux_sym_373
  have h_step_6337 : aux_sym_5701 20 (100 ^ 1) s (aux_sym_2532 19 (100 ^ 3) (m + aux_decl_53 s)) := (bound (aux_lem_14728 s) h_step_17870 c₆ (aux_sym_4865 _) (by omega) hm).mono
  exact (congrArg (AuxNs397 _ _) (aux_sym_7073 k)).mp (aux_sym_216 aux_sym_3597 ht mem (fun A v => (aux_sym_5665 A v).mono aux_le_lem_440) gp c₃ (aux_sym_5409.mono c₄) (aux_sym_5409.1.trans (c₂.trans h_step_6337)) aux_sym_8863 xz aux_sym_7754)
end AuxNs2186.AuxNs4003.Y
