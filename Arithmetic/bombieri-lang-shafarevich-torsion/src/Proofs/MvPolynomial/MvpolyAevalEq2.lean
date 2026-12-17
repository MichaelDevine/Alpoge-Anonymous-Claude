import Proofs.MvPolynomial.MvpolySubmodulePrime12
import Proofs.MvPolynomial.MvpolyRingHomAlgHomLe3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open MvPolynomial aux_sym_5167.aux_sym_10058.AuxNs781

namespace AuxNs1456

theorem aeval_eq_of_mvpoly_lem_34 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem aux_eq_lem_15623 (r : ℕ) : auxDef_8719 r AuxNs477.AuxNs4792.aux_sym_1845 = AuxNs4792.aux_sym_1845 := rfl

theorem aux_eq_lem_6817 (r : ℕ) : auxDef_8719 r AuxNs477.AuxNs4792.aux_decl_84 = AuxNs4792.aux_decl_84 := rfl

theorem aux_eq_lem_15526 (r : ℕ) : auxDef_8719 r AuxNs477.AuxNs4792.aux_sym_1180 = AuxNs4792.aux_sym_1180 := rfl

theorem aux_eq_lem_7027 (r : ℕ) : auxDef_8719 r AuxNs477.AuxNs4792.aux_sym_2686 = AuxNs4792.aux_sym_2686 := rfl

end AuxNs1456

open AuxNs1456 in
theorem aux_lem_19183 : AuxNs1456 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    aux_sym_5167.AuxNs477.aux_sym_9507.aux_lem_7237 K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => auxDef_8719 r y.1) Q₁, rename (fun y => auxDef_8719 r y.1) Q₂,
    rename (fun y => auxDef_8719 r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : AuxNs477.AuxNs4792 r × Fin 1 => auxDef_8719 r y.1)) hQ
  simp only [aux_sym_5167.AuxNs477.aux_sym_9507.aux_sym_4367, aux_sym_5167.AuxNs477.aux_sym_9507.mvpolyDef_27, map_add, map_mul, map_sub, map_pow,
    rename_X, rename_C, aeval_eq_of_mvpoly_lem_34, aux_eq_lem_15623, aux_eq_lem_6817, aux_eq_lem_15526,
    aux_eq_lem_7027] at hR
  have aux_sym_6589 : (fun i => rename (fun y : AuxNs477.AuxNs4792 r × Fin 1 => auxDef_8719 r y.1)
      (![X (AuxNs477.AuxNs4792.aux_sym_1845, 0), X (AuxNs477.AuxNs4792.aux_decl_84, 0)] i)) =
      ![(X AuxNs4792.aux_sym_1845 : MvPolynomial (AuxNs4792 r) K), X AuxNs4792.aux_decl_84] := by
    funext i
    fin_cases i <;> simp [aux_eq_lem_15623, aux_eq_lem_6817]
  rw [aux_sym_6589] at hR
  exact hR

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
