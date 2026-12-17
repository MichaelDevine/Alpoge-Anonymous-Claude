import Proofs.MvPolynomial.MvpolyMatrixDetEq83
import Proofs.Matrix.MatrixDetRingHom37

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1170
open aux_sym_6671 aux_sym_4729.K
theorem aux_sym_8221 (σ : ℂ ≃+* ℂ) {S : Set ℂ} (h : ∀ z ∈ S, σ z = z) {z} (m : z ∈ IntermediateField.adjoin ℚ S) : σ z = z := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact map_ratCast σ x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem aux_sym_3273 {b : ℕ} (h : aux_sym_6058 b) : ∃ ζ, aux_sym_1701 (A 1 b) ζ ∧ IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ ↔ aux_sym_4831 b σ := by
  obtain ⟨-, -, ζ, a, i, e, -⟩ := AuxNs366.aux_sym_4696 b {z | aux_sym_1701 b z} h fun _ => id
  exact ⟨ζ, a, (i.tower_top (A := ℚ)).isAlgebraic, fun σ => ⟨fun s z m => aux_sym_8221 σ (S := {ζ}) (fun x (q : x = ζ) => q ▸ s)
    (e.ge (IntermediateField.subset_adjoin _ _ m)), fun s => aux_sym_8221 σ s (e.le (IntermediateField.mem_adjoin_simple_self _ _))⟩⟩
theorem aux_decl_336 (cn : aux_sym_10665.auxDef_10560) (aux_sym_822 : aux_sym_2962.aux_sym_7375) (aux_sym_7353 : aux_sym_2962.mvpolyTraceRingHomDef) (it : aux_sym_2962.auxDef_4442) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (c2 : aux_sym_6671.F.aux_sym_2246) (un : aux_sym_2962.auxDef_10752) (aux_sym_9982 : AuxStruct23.auxDef_13616)
    (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_5655 : aux_sym_6671.F.AuxNs5713) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (aux_sym_8116 : aux_sym_2962.complexEventuallyNhdsDef_17) (el : aux_sym_2962.nhdsNormExpDef) (fx : aux_sym_2962.auxDef_10392)
    (aux_sym_8248 : aux_sym_2962.algHomDef_153) (aux_sym_4565 : aux_sym_2962.auxDef_10205) (aux_sym_10261 : aux_sym_2962.matrixNhdsIUnionDef) (aux_sym_8265 : aux_sym_2962.auxDef_9343) (hk : aux_sym_2962.auxDef_11297) {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_11640 F := fun D R q K Y T => by
  obtain ⟨e, he, -⟩ := aux_sym_2 D
  obtain ⟨N₀, n0, n1, mk⟩ := aux_lem_8799 aux_sym_10256 aux_sym_2926 aux_sym_2 aux_sym_8116 el fx aux_sym_8248 aux_sym_5655 aux_sym_1033 (aux_sym_9924 q.sd (aux_sym_10656 g R))
    (q.gen R le_rfl 3 ⟨three_pos, dvd_rfl, le_trans (by norm_num) q.sd.1⟩) he
  have fr : ∀ M, F R ≤ F (max R (N₀ * M)) := fun M => g.mono (le_max_left _ _)
  choose ζ aux_sym_7014 aux_sym_619 aux_sym_2634 using fun M => aux_sym_3273 (b := F (max R (N₀ * M))) (q.sd.1.trans ((aux_sym_10656 g R).trans (fr M)))
  obtain ⟨C, c1, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := aux_sym_2962.AuxNs5054.AuxNs6001.card_lt_of_ring_hom_complex_lem (K := K) (Y := Y) cn aux_sym_822 aux_sym_7353 it aux_sym_6198 c2 un aux_sym_9982 aux_sym_10256 aux_sym_2926 aux_sym_2 aux_sym_8116 el aux_sym_4565 aux_sym_10261 aux_sym_8265 hk he n0 mk ζ
    fun M a b => ⟨aux_sym_619 M, fun σ s => have f := (aux_sym_2634 M σ).1 s
      ⟨(aux_sym_2634 3 σ).2 fun z m => f z (aux_lem_7231 m (g.mono (max_le_max_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd a b))))),
        fun i j => f _ (aux_lem_7231 (P.aux_sym_2284 Complex.ofRealHom (of_ring_hom_complex_lem_49 q.sd Complex.ofRealHom (aux_sym_2962.MatrixTraceNs8.aux_sym_119 aux_sym_8116 he) i j))
          (((aux_le_lem_6523 (by omega) R).trans (g.le R)).trans (fr M))),
        T _ (le_max_left _ _) _ ⟨mul_pos n0 a, b.mul_left _, le_max_right _ _⟩ σ f⟩⟩
  refine ⟨C, c1, aux_sym_10146, fun B l M m => ⟨aux_sym_10046 ▸ aux_lem_7231 (aux_sym_7014 M) ?_, aux_sym_4544 M m.1 m.2.1⟩⟩
  have a1 : ∀ x, A 1 x ≤ F x := fun x => (aux_le_lem_6523 (by omega) x).trans (g.le x)
  have a2 : N₀ ≤ F (F B) := n1.trans (((aux_le_lem_6523 (by omega) _).trans (g.le _)).trans (g.mono (g.mono l)))
  have a3 : B ≤ F (F B) := (aux_sym_10656 g _).trans (aux_sym_10656 g _)
  have aux_sym_6438 : F (F B) * F (F B) ≤ F (F (F B)) := le_trans (by
    rw [← sq]; exact (Nat.pow_le_pow_left (Nat.le_add_right _ 3) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))) ((aux_sym_4865 _).trans (a1 _))
  exact (a1 _).trans ((g.mono (g.mono (max_le (l.trans (a3.trans (aux_sym_10656 g _))) ((Nat.mul_le_mul a2 (m.2.2.trans a3)).trans aux_sym_6438)))).trans
    (aux_lem_14776 g (j := 5) (k := 99) (by omega) B))

end aux_sym_4729.aux_sym_6445.AuxNs1170
