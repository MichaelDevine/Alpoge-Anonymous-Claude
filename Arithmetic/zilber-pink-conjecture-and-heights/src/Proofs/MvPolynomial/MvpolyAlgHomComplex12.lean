import Proofs.IntermediateField.IntermediateFieldMvpolyComplex7
import Proofs.Matrix.MatrixSubmoduleComplex16
import Proofs.MvPolynomial.MvpolyComplexFinset11

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_7689
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_9078.F (aux_sym_4243)
open AuxNs893 (AuxNs2430 AuxNs473)
open aux_sym_4729 (A)

theorem of_complex_lem_430 {P κ : Type} {Y : Set P} {θ : P → κ → ℂ} {R : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : AuxNs2430 R 𝒢) :
    aux_sym_9078.F.aux_sym_223 Y (aux_sym_4243 θ) (AuxNs473 Y θ 𝒢 0) := by
  refine ⟨(fun F p => aeval (Sum.elim 0 (θ p)) F) '' 𝒢, Set.forall_mem_image.2 fun F m => ?_,
    Set.ext fun p => and_congr_right' ⟨fun i _ ⟨F, m, e⟩ => (congrFun e p).symm.trans (i F m), fun i F m => i _ ⟨F, m, rfl⟩⟩⟩
  obtain ⟨k, i⟩ := (h F m).2
  rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
  refine ⟨k, _, ((show F.IsHomogeneous k from i).rename_isHomogeneous (f := Sum.elim Fin.elim0 id)).map (algebraMap ℤ ℂ), fun _ => trivial,
    funext fun p => ?_⟩
  rw [eval_map, eval₂_rename, aeval_def]
  exact congrArg (F.eval₂ _ ·) (funext (Sum.rec (·.elim0) fun _ => rfl))
theorem aux_lem_32754 (a : AuxStruct182) (y : AuxStruct44) (t : auxDef_6380) (l1 : finrankDef_40) (am : auxDef_7238) (fx : aux_sym_3620.aux_sym_4831) (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (aux_sym_9569 : aux_sym_4729.U.aux_sym_1448) (aux_sym_8248 : complexProdDef_9) (lm : complexDef_656) (aux_sym_3843 : complexProdDef_22)
    (aux_sym_10871 : aux_sym_4376) (S : aux_sym_10109) (zp : auxDef_3173 S) : auxDef_8754 S := fun g r M B h => by
  obtain ⟨𝒯, aux_sym_1403⟩ := h.mod
  obtain ⟨b₀, d⟩ := aux_exists_lem_512 fx aux_sym_1403 (top a t l1 h)
  have k : ∀ j, ∃ h_step_11405 h_step_34343, aux_sym_4191 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M)) (aux_sym_1043 M ⊥) (aux_sym_10315 M ⊥) j ((g + r) ^ 2 + B.E.n) h_step_11405 h_step_34343 ∧ ∀ R, ∃ c,
      ∀ 𝒢, AuxNs2430 R 𝒢 → auxDef_13222 (aux_sym_6742.aux_sym_861 j (B.X r)) (aux_sym_6742.aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M))) h_step_11405 c
        (AuxNs473 (aux_sym_6742.aux_sym_861 j (B.X r)) (aux_sym_6742.aux_sym_9569 (aux_sym_2838 (aux_sym_2832.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := fun j => by
    obtain ⟨E, e, p, -⟩ := aux_sym_9569 B.D j
    obtain ⟨B', rfl⟩ := am (g * j) E
    obtain ⟨M₀, m0, z⟩ := aux_sym_2832.AuxNs1460.aux_decl_400 (lm (g * j)) (zp (g * j))
    have m := Nat.mul_pos h.aux_sym_5807.1 m0
    have aux_sym_9946 := h.aux_sym_5807.2.1.mul_right M₀
    obtain ⟨h', z⟩ := z (M * M₀) m (dvd_mul_left _ _)
    replace h' := h' aux_sym_9946 (r * j) B' _ _ _ ((S.C B'.D).base _ m aux_sym_9946).1
    obtain ⟨c, h_step_4764, aux_sym_1573⟩ := h'.aux_sym_5807.2.2.1
    obtain ⟨⟨h_step_6179, aux_sym_5355⟩, -⟩ := a.b.aux_sym_4840 _ (r * j) _ c h_step_4764 aux_sym_1573
    obtain ⟨𝒟, ε, -, q⟩ := AuxNs893.aux_sym_220.aux_lem_26175 a.l.fld_1691 (a.b.aux_sym_9596 _ _ _ c h_step_4764 aux_sym_1573) aux_sym_5355
    have u : aux_sym_4243 (aux_sym_2838 (B := B') 𝒟.θ ((S.C B'.D).θ (M * M₀))) = aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co (M * M₀)) ((S.C B'.D).θ (M * M₀))) :=
      aux_sym_2832.aux_sym_604.aux_eq_lem_2414 (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B'.D).θ (M * M₀) x.2 i.2) (q x.1 i.1)) _
    replace z : aux_sym_9078.F.auxDef_7149 (B'.X (r * j)) (aux_sym_4243 (aux_sym_2838 𝒟.θ ((S.C B'.D).θ (M * M₀)))) (aux_sym_1043 (M * M₀) ⊥) := z (r * j) ⊥ 𝒟 aux_sym_9946 B'
    rw [u] at z
    obtain ⟨h_step_46489, aux_sym_6072⟩ := h'.mod
    obtain ⟨h_step_41404, aux_sym_4182⟩ := aux_sym_6742.aux_lem_30084 aux_sym_1403 j
    obtain ⟨x1, aux_sym_9368⟩ := aux_sym_3843 g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h'
    refine ⟨_, _, x1, fun R => ?_⟩
    choose! ω o using fun 𝒢 (i : AuxNs2430 R 𝒢) => aux_exists_lem_116 (aux_sym_1043 := auxDef_11560 e M) fx aux_sym_4182 (((aux_lem_12160 fx aux_sym_6072 z
      ((aux_sym_8248 g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h').1 _ (of_complex_lem_430 i))).image (aux_sym_9054 e M)).subset fun W w =>
        (aux_sym_9368 _ W (of_complex_lem_430 i) w).imp fun _ v => ⟨v.1, v.2.symm⟩)
    obtain ⟨s, -, v⟩ := aux_sym_2832.aux_sym_604.box (Fin 0 ⊕ (Fin j → aux_sym_2832.aux_sym_3063 g r M × Fin ((S.C B.D).r M))) R
    obtain ⟨c, l⟩ := (s.finite_toSet.finite_subsets.image ω).bddAbove
    exact ⟨c, fun 𝒢 i => aux_lem_2544 (o 𝒢 i) (l ⟨𝒢, fun F m => v F ⟨(p1 _ F R _ (i F m).1).1, fun μ => by
      exact_mod_cast (p1 _ F R _ (i F m).1).2 μ⟩, rfl⟩)⟩
  choose h_step_11405 h_step_34343 k c k' using k
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ : ∃ b, aux_sym_4729.aux_sym_6058 b ∧ Fintype.card (aux_sym_2832.aux_sym_3063 g r M × Fin ((S.C B.D).r M)) ≤ b ∧ b₀ ≤ b ∧ (g + r) ^ 2 + B.E.n ≤ b :=
    (((Filter.eventually_ge_atTop 65536).and ((Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      (Filter.eventually_ge_atTop _))))).exists
  obtain ⟨C, c1, c2⟩ : ∃ C : ℕ → ℕ, Monotone C ∧ ∀ R j, j ≤ R → c j R ≤ C R := ⟨_, (partialSups fun R => partialSups (c · R) R).monotone,
    fun R j l => (le_partialSups_of_le (c · R) l).trans (le_partialSups (fun R => partialSups (c · R) R) R)⟩
  have am : ∀ k, Monotone (A k) := (ack_mono_right 6).iterate
  have f1 : Monotone fun d => A 3 (C (A 3 (d + b)) + d + b) := fun x z l =>
    am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3 (Nat.add_le_add_right l b))) l) b)
  refine ⟨_, fun x z l => f1.iterate _ (Nat.add_le_add_right l b), aux_sym_8235 fx _ _ _ _ 𝒯 _ b _ aux_sym_1403 (top a t l1 h) aux_sym_8407 aux_sym_6691 (AuxNs893.A.AuxNs6861.mono d aux_sym_5404) f1
    (fun x => (aux_le_lem_6523 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))) (aux_sym_10871 _ _ _ _ 𝒯 _ _ b C aux_sym_1403 (aux_lem_4504 a t l1 h) (aux_lem_10918 a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) aux_sym_8407 aux_sym_6691 c1 fun R j l => ⟨h_step_11405 j, h_step_34343 j, ⟨(k j).sub, (k j).aux_sym_4293,
        fun Y Z p aux_sym_7635 aux_sym_4725 T aux_sym_5959 aux_sym_6145 => ((k j).up Y Z p aux_sym_7635 aux_sym_4725 T aux_sym_5959 aux_sym_6145).imp fun _ v => ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 aux_sym_9087) le_rfl)⟩,
          (k j).low⟩, fun 𝒢 i => aux_lem_2544 (k' j R 𝒢 i) (c2 R j l)⟩)⟩
end AuxNs5875.aux_sym_7689
