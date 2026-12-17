import Proofs.IntermediateField.IntermediateFieldDerivationMatrixMem2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyIff2
import Proofs.IntermediateField.IntermediateFieldSubmoduleAlgHom3

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs1502
open MvPolynomial Set IntermediateField GT aux_sym_9017.IntermediateFieldNumberFieldNs6
open AuxNs5946 (aux_sym_7787)

theorem aux_sym_5190 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) {K F R L : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [Algebra.IsAlgebraic K F] (j : R →ₐ[K] L) (ge : aux_sym_9017.AuxNs360 K R) (fr : aux_sym_9017.aux_sym_311 F j) {n m δ : ℕ} {z : Fin n → R}
    {D : Fin n → Derivation K R R} (b : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) (m0 : 0 < m) (le : m ≤ δ) {s : R} {w : Fin (n + 1) → R} (s0 : s ≠ 0)
    (hs : AuxNs315 D m s) (hw : ∀ i, AuxNs315 D m (s * w i)) (top : adjoin K (range w) = ⊤) : AuxNs345 δ F L := by
  have aux_sym_5862 := up j fr.1 top
  have f : (⊤ : IntermediateField F L).FG := aux_sym_5862 ▸ fg_adjoin_of_finite (finite_range _)
  obtain ⟨D', aux_sym_4243, -⟩ := (aux_sym_7649 F L f _ (j ∘ z) (aux_decl_19 j b fr.2)).1
  have e := aux_sym_8860 K F L R j ge fr _ z D D' m ⟨top ▸ fg_adjoin_of_finite (finite_range _), b, fun a c => (Matrix.ext_iff.2 du a c).trans Matrix.one_apply⟩ aux_sym_4243
  have mem : ∀ g, AuxNs315 D m g → j g ∈ aux_sym_9017.aux_sym_4644 D' m := fun g h => e.ge (Submodule.subset_span ⟨g, AuxNs5783.mem_of_derivation_lem_38 h, rfl⟩)
  have aux_sym_3336 : j s ≠ 0 := (map_ne_zero j).2 s0
  obtain ⟨n', z', D'', m', g, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := AuxNs5783.aux_sym_5807 m0 ((aux_sym_8551 F L f _ _ D' aux_sym_4243 m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, mem s hs, aux_sym_3336⟩,
    of_intermediate_field_lem_46 (top_le_iff.1 (aux_sym_5862.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, mem _ (hw i), _, mem s hs, by
      rw [map_mul, mul_div_cancel_left₀ _ aux_sym_3336, Function.comp_apply]⟩))))⟩)
  exact ⟨n', z', D'', m', g, a1, a2, a3, aux_sym_6438.trans le, aux_sym_6135⟩

theorem aux_sym_8025 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) : AuxNs2186.auxDef_12649 := by
  rintro ⟨G, cG, un⟩
  obtain ⟨δ, h_step_24808, hδ⟩ := size
  refine ⟨_, aux_sym_62 cG h_step_24808, fun σ n hn m hm K R _ _ _ _ z D r ψ hd ge b du aux_sym_6589 hψ ht => ⟨_, le_rfl, ?_⟩⟩
  obtain ⟨d1, d2⟩ := hδ σ n m hn.2 hm.1 hm.2
  have h_step_8133 : n + 1 ≤ δ σ := (Nat.succ_le_succ hn.2).trans d2
  have mem : ∀ g, g ∈ Submodule.span K (range ψ) ↔ AuxNs315 D m g := Set.ext_iff.1 hψ
  obtain ⟨aux_sym_1305, f1⟩ := aux_lem_433 ht
  obtain ⟨s, hs, s0, w, hw, aux_sym_5436, top⟩ := gen hn.1 b aux_sym_1305 (Submodule.span K (range ψ)) f1
  obtain ⟨_, E, _, hE, aux_sym_6829⟩ := aux_sym_240 K (hd.trans (Nat.le_of_succ_le d2))
  obtain ⟨E', aux_sym_3392, mE'⟩ := aux_decl_782 (k := aux_sym_7787) E
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 K R aux_sym_1305 aux_sym_7787
  have aux_sym_5862 := up j fr.1 top
  have f : (⊤ : IntermediateField aux_sym_7787 L).FG := aux_sym_5862 ▸ fg_adjoin_of_finite (finite_range _)
  have g2 : AuxNs345 (δ σ) aux_sym_7787 (⊤ : IntermediateField aux_sym_7787 L) := aux_sym_5190 aux_sym_7649 aux_sym_8860 aux_sym_8551
    ((((topEquiv (F := aux_sym_7787) (E := L)).symm : L →ₐ[aux_sym_7787] (⊤ : IntermediateField aux_sym_7787 L)).restrictScalars K).comp j) ge
    ⟨up _ (intermediate_field_alg_hom_eq_lem f).2 fr.1, (topEquiv (F := aux_sym_7787) (E := L)).trdeg_eq.trans fr.2⟩ b du hm.1 (hm.2.trans (Nat.le_of_succ_le d2)) s0 ((mem _).1 hs) (fun i => (mem _).1 (hw i)) top
  have h_step_42882 := aux_lem_32481 (F := aux_sym_7787) j aux_sym_5436
  obtain ⟨a, c, aux_sym_572, aux_sym_3338, aux_sym_10896, nb⟩ := aux_sym_94 hn.1 h_step_8133 (j ∘ w) aux_sym_5862 h_step_42882
  refine aux_sym_216 j (aux_sym_4751.1 K aux_sym_7787 L R j aux_sym_1305 ge fr).2.1 (fun j => {g | AuxNs315 D j g}) (fun O _ _ => ⟨1, 0, by simp⟩)
    (fun _ _ _ _ p q O o c => aux_sym_6165 O (fun u : Fin n → O => (Matrix.of fun i j => D i (u j)).det) (p O o c) (q O o c)) hm.1 ψ hψ hs s0 w hw h_step_42882 aux_sym_6589
    fun P₀ aux_sym_2935 g => ?_
  obtain ⟨P, p, ⟨x, q, q'⟩, e⟩ := un aux_sym_7787 (δ σ) (n + 1) h_step_8133 ∅ algebraicIndependent_empty E' (aux_sym_3392.trans_le hE) {x | eval x P₀ = 0}
    ⟨{P₀}, fun A hA => by rw [hA]; exact aux_sym_2935.trans d1, by simp⟩ ⟨L, _, _, j ∘ w, a, c, ⊤, g, aux_sym_572, aux_sym_3338, aux_sym_10896, nb, g2⟩
  exact ⟨P, p, ⟨x, q, q'⟩, fun y hy => e _ ⟨hy, fun i => mE' _ (aux_sym_6829 (y i))⟩⟩
end AuxNs2186.AuxNs1502
