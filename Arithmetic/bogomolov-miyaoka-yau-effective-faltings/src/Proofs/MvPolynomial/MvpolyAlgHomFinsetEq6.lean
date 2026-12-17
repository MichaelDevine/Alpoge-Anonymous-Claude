module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1476
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable (S : AuxNs1802)

private theorem aux_eq_lem_9235 (c : S.G.AuxStruct13 S.E) : S.const S.E c = c :=
  (S.G.aux_lem_17408 S.homogeneous _ (AuxNs3590.AuxStruct13.aux_lem_21389 c)).ext
    (by simpa using AuxNs3590.AuxStruct13.aux_lem_21389 c)

private def mvpolyAevalDef_102 (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (Sum.elim X fun i => C (c i)) (S.G.law j l)

private theorem alg_hom_aeval_eq_lem_12 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) (v : Fin (S.r + 1) → L) :
    aeval v (mvpolyAevalDef_102 S j c l) = aeval (Sum.elim v fun i => algebraMap S.E L (c i)) (S.G.law j l) := by
  change ((aeval v).restrictScalars S.k) (mvpolyAevalDef_102 S j c l) = _
  rw [mvpolyAevalDef_102, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext s
  cases s <;> simp

theorem mem_of_finset_lem_34 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (h_step_23698 : AuxNs4747 G)
    {g m : ℕ} {θ : S.k} (hS : S.AuxNs3915 g θ) (hgm : g ≤ m) {Ω : Type} [Field Ω] [CharZero Ω]
        [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin
        (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.AuxNs3565 g P o ξ T) {x : S.G.AuxStruct13 S.E} {w : Fin
        (S.r + 1) → S.E}
    (hx : x.AuxNs346 w) (hgen : AuxNs1889 (G^[6] m) ξ T w) {u : S.G.AuxStruct13 S.E} {c : Fin (S.r + 1) → S.E}
        (hu : u.AuxNs346 c)
    (hc : ∀ l, aux_sym_6190 m fun _ : Unit => c l)
        (hxu : x + u ∈ S.aux_sym_2671 P) : u ∈ S.aux_sym_9847 P := by
  classical
  have hR : AuxNs32.aux_sym_309 G := hT.1.2.1
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t :=
    (S.aux_iff_lem_1309 _).1 hP.2.2.1
  set c' := (-u).1.rep
  have h_step_35874 : (-u).AuxNs346 c' := AuxNs3590.AuxStruct13.aux_lem_21389 _
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E x (-u) w c' hx h_step_35874
  have hj' : aeval w (mvpolyAevalDef_102 S j c' l₀) ≠ 0 := by
    rw [alg_hom_aeval_eq_lem_12]
    simpa using hj
  have h_step_20422 : (x + u).AuxNs346 fun l => aeval w (mvpolyAevalDef_102 S j c' l) := by
    have h : (x - -u).AuxNs346 fun l => aeval (Sum.elim w c') (S.G.law j l) :=
      S.G.sound S.E x (-u) w c' hx h_step_35874 j l₀ hj
    rw [sub_neg_eq_add] at h
    convert h using 2 with l
    rw [alg_hom_aeval_eq_lem_12]
    simp
  have h_step_2106 : aeval ξ (mvpolyAevalDef_102 S j c' l₀) ≠ 0 := fun h0 => hj' (hgen.1 _ h0)
  have h_step_51376 : (S.const Ω (-u)).AuxNs346 fun l => algebraMap S.E Ω (c' l) :=
    S.G.aux_lem_17408 S.homogeneous _ h_step_35874
  have hη : (P + S.const Ω u).AuxNs346 fun l => aeval ξ (mvpolyAevalDef_102 S j c' l) := by
    have aux_sym_8036 : aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l₀) ≠ 0 := by
      rwa [← alg_hom_aeval_eq_lem_12]
    have h : (P - S.const Ω (-u)).AuxNs346 fun l =>
        aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l) :=
      S.G.sound Ω P _ ξ _ hP.2.1 h_step_51376 j l₀ aux_sym_8036
    rw [map_neg, sub_neg_eq_add] at h
    convert h using 2 with l
    exact alg_hom_aeval_eq_lem_12 S j c' l ξ
  have hcs : ∀ l, aux_sym_9536 m (fun t : T => ξ t) (algebraMap S.E Ω (c l)) := by
    intro l
    obtain ⟨H, hH, hb, hz⟩ := hc l
    refine ⟨rename (fun _ : Unit => (none : Option T)) H, fun h => hH ?_, hb.rename _, ?_⟩
    · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
    · rw [aeval_rename]
      have : ((fun o : Option T => o.elim (algebraMap S.E Ω (c l)) fun t : T => ξ t) ∘
          fun _ : Unit => (none : Option T)) = algebraMap S.E Ω ∘ fun _ => c l := rfl
      rw [this, aeval_algebraMap_apply, hz, map_zero]
  have h_step_15762 : (S.const Ω u).AuxNs346 fun l => algebraMap S.E Ω (c l) := S.G.aux_lem_17408 S.homogeneous _ hu
  obtain ⟨-, b, -, hb, hbs⟩ := AuxNs1802.aux_exists_lem_369 S hR hG (hS.mono hgm) hyT hP.2.1 h_step_15762
    (fun l => (hP.2.2.2 l).mono hgm) hcs
  have hr' : S.r + 1 ≤ G^[3] m := hr.trans (hgm.trans (hG.aux_sym_582 3 m))
  have hle : G (G^[3] m) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hG.aux_sym_3857 (by norm_num) le_rfl
  have h_step_30811 : P.AuxNs3351 S.E (P + S.const Ω u) :=
    h_step_23698 S (G^[3] m) Ω Ω P o ξ T hr' (hP.mono (hgm.trans (hG.aux_sym_582 3 m))) (Fin (S.r + 1)) ξ T w
      (by simpa using hr') hP.2.2.1 (hgen.mono hle) (P + S.const Ω u) (x + u)
      (fun l => mvpolyAevalDef_102 S j c' l) b hη h_step_20422 hb hbs hxu
  rw [S.aux_iff_lem_1318]
  intro p hp
  have h := AuxNs1802.IntermediateFieldNumberFieldNs17.aux_lem_4870 S hp u
  rw [aux_eq_lem_9235] at h
  exact AuxNs3590.AuxStruct13.AuxNs3351.trans h_step_30811 h

end AuxNs3019.AuxNs3294.AuxNs1476
