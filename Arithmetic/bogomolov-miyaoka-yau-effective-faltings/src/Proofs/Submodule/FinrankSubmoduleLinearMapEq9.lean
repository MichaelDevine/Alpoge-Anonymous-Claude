import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

namespace aux_sym_5167.AuxNs6291.Pair.FinrankSubmoduleNs5

open Module

section Rank
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem finrank_submodule_eq_lem_9 (f : V →ₗ[k] V') (S : Submodule k V) [FiniteDimensional k S] :
    finrank k (S.map f) + finrank k (LinearMap.ker f ⊓ S : Submodule k V) = finrank k S := by
  have h1 := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h1
  have h2 : (LinearMap.ker (f.domRestrict S)).map S.subtype = LinearMap.ker f ⊓ S := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h1

theorem finrank_le_of_submodule_linear_map_lem_2 (f : V →ₗ[k] V') {T W : Submodule k V} [FiniteDimensional k W]
    (h : T ≤ W) :
    finrank k (W.map f) + finrank k T ≤ finrank k W + finrank k (T.map f) := by
  have : FiniteDimensional k T := Submodule.finiteDimensional_of_le h
  have hW := finrank_submodule_eq_lem_9 f W
  have hT := finrank_submodule_eq_lem_9 f T
  have : FiniteDimensional k (LinearMap.ker f ⊓ W : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hm := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) h)
  omega

end Rank

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem linear_map_eq_of_submodule_lem_2 (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.fst k F F') = V.map (LinearMap.fst k F F') ^ n :=
  Submodule.map_pow V (AlgHom.fst k F F') n

theorem linear_map_eq_of_submodule_lem (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.snd k F F') = V.map (LinearMap.snd k F F') ^ n :=
  Submodule.map_pow V (AlgHom.snd k F F') n

theorem linear_map_of_submodule_lem (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.fst k F F') =
      V.map (LinearMap.fst k F F') * W.map (LinearMap.fst k F F') :=
  Submodule.map_mul V W (AlgHom.fst k F F')

theorem linear_map_of_submodule_lem_2 (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.snd k F F') =
      V.map (LinearMap.snd k F F') * W.map (LinearMap.snd k F F') :=
  Submodule.map_mul V W (AlgHom.snd k F F')

theorem of_submodule_lem_47 {X : Frame k F} {X' : Frame k F'} {g : ℕ} {U V : Submodule k (F × F')}
    (aux_sym_5952 : AuxNs4045 X X' g U) (h : V ≤ U) : AuxNs4045 X X' g V :=
  ⟨aux_sym_5952.aux_sym_2928, aux_sym_5952.aux_sym_6434, h.trans aux_sym_5952.le, fun u hu => aux_sym_5952.inj u (h hu)⟩

theorem of_submodule_lem_33 [AuxNs699 k F] (hL : AuxNs2638) {X : Frame k F} {X' : Frame k F'} {g : ℕ}
    {U : Submodule k (F × F')} (aux_sym_5952 : AuxNs4045 X X' g U) : FiniteDimensional k U := by
  have : FiniteDimensional k (X.R 2 0) := hL.fld_1753 k F _
  let f : U →ₗ[k] X.R 2 0 := ((LinearMap.fst k F F').domRestrict U).codRestrict (X.R 2 0)
    fun u => (aux_sym_5952.le u.2).1
  refine Module.Finite.of_injective f ?_
  intro u v huv
  have h1 : (u : F × F').1 = (v : F × F').1 := congrArg Subtype.val huv
  have h2 := aux_sym_5952.inj ((u : F × F') - v) (U.sub_mem u.2 v.2) (Or.inl (by simp [h1]))
  exact Subtype.ext (sub_eq_zero.mp h2)

theorem aux_sym_188 (hS : AuxNs57) [AuxNs699 k F] [AuxNs699 k F'] {X : Frame k F} {X' : Frame k F'} {g : ℕ} :
    ∀ (a : ℕ) (U : Submodule k (F × F')) (E : AuxNs84 k F) (E' : AuxNs84 k F'), AuxNs4045 X X' g U →
      finrank k U = 2 * g + 1 + a → U.map (LinearMap.fst k F F') ≤ aux_sym_2217 k E →
      aux_sym_311 (U.map (LinearMap.snd k F F')) E' →
      ∃ V ≤ U, ∃ E₁ : AuxNs84 k F, finrank k V = 2 * g + 1 ∧ E₁.aux_sym_377 + a = E.aux_sym_377 ∧
        V.map (LinearMap.fst k F F') ≤ aux_sym_2217 k E₁ ∧ aux_sym_311 (V.map (LinearMap.snd k F F')) E' := by
  intro a
  induction a with
  | zero => exact fun U E E' _ hU hE h_step_42058 => ⟨U, le_rfl, E, by simpa using hU, by simp, hE, h_step_42058⟩
  | succ a ih =>
    intro U E E' aux_sym_5952 hU hE h_step_42058
    obtain ⟨U₁, hU₁, E₁, hd, aux_sym_8921, h_step_20940, h_step_22181⟩ := hS k F F' X X' g U aux_sym_5952 (by omega) E E' hE h_step_42058
    obtain ⟨V, hV, E₂, h1, h2, h3, h4⟩ := ih U₁ E₁ E' (of_submodule_lem_47 aux_sym_5952 hU₁) (by omega) h_step_20940 h_step_22181
    exact ⟨V, hV.trans hU₁, E₂, h1, by push_cast; omega, h3, h4⟩

theorem aux_le_lem_4247 [AuxNs699 k F] (hL : AuxNs2638) (A B : AuxNs84 k F) :
    aux_sym_2217 k A * aux_sym_2217 k B ≤ aux_sym_2217 k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf h hh
  rw [hL.aux_sym_3971 k F] at hf hh ⊢
  intro P
  exact P.aux_lem_27824 (by rw [Finsupp.add_apply]; omega) (P.aux_sym_1014 hL.aux_sym_7194 (hf P) (hh P))

theorem aux_le_lem_5802 [AuxNs699 k F] (hL : AuxNs2638) (A : AuxNs84 k F) (n : ℕ) :
    aux_sym_2217 k A ^ n ≤ aux_sym_2217 k ((n : ℤ) • A) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using alg_hom_mem_lem_73 (F := F) hL.aux_sym_3971 hL.fld_124 (1 : k)
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((aux_le_lem_4247 hL _ _).trans (le_of_eq ?_))
    congr 1
    push_cast
    rw [add_smul, one_smul]

theorem finrank_le_lem_14 [AuxNs699 k F] (hL : AuxNs2638) (D : AuxNs84 k F) :
    (finrank k (aux_sym_2217 k D) : ℤ) ≤ max (D.aux_sym_377 + 1) 0 := by
  rcases lt_or_ge D.aux_sym_377 0 with h | h
  · rw [hL.fld_544 k F D h]
    simp
  · exact (hL.fld_1456 k F D h).trans (le_max_left _ _)

end aux_sym_5167.AuxNs6291.Pair.FinrankSubmoduleNs5
