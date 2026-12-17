module
public import Proofs.Derivation.DerivationMvpolySubmodule13

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs4261
open MvPolynomial TrivSqZeroExt AuxNs5208
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

def derivationAlgHomDef_5 (D : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  algHomDef_150 (AlgHom.id k _) (fun u => inl (D u.fst) + inr (D u.snd)) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [D.leibniz, smul_eq_mul] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

def aux_decl_498 (D' : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  algHomDef_150 ((derivationAlgHomDef_34 D').comp (fstHom k L L)) (fun u => derivationAlgHomDef_34 D' u.snd) (fun a b => by simp)
    (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem eq_of_derivation_lem_596 (D : Derivation k L L) :
    (derivationAlgHomDef_5 D).comp (inlAlgHom k L L) = (aux_sym_6262 L).comp (derivationAlgHomDef_34 D) :=
  AlgHom.ext fun t => by ext <;> simp [derivationAlgHomDef_5, aux_eq_lem_4927, eq_of_alg_hom_lem_192, eq_of_derivation_lem_151]

theorem eq_of_derivation_lem_109 (D' : Derivation k L L) :
    (aux_decl_498 D').comp (inlAlgHom k L L) = (inlAlgHom k (DualNumber L) (DualNumber L)).comp (derivationAlgHomDef_34 D') :=
  AlgHom.ext fun t => by ext <;> simp [aux_decl_498, eq_of_alg_hom_lem_192, eq_of_derivation_lem_151]

theorem aux_eq_lem_3359 :
    (inlAlgHom k (DualNumber L) (DualNumber L)).comp (inlAlgHom k L L) = (aux_sym_6262 L).comp (inlAlgHom k L L) :=
  AlgHom.ext fun t => by ext <;> simp [aux_eq_lem_4927]

end AuxNs4261

open MvPolynomial TrivSqZeroExt AuxNs5208 AuxNs4261 in
theorem aux_lem_10235 : AuxNs4261 := by
  intro k _ r ι ρ T o e c h0 ht hc L _ _ b x hb hxb h_step_55536 a D D'
  obtain ⟨P, hP⟩ := T.aux_sym_4273 hb hxb h_step_55536
  have aux_sym_4717 : ∀ D : Derivation k L L, T.aux_sym_6738 (T.map (derivationAlgHomDef_34 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) := fun D =>
    hc L b x (fun l => D (x l)) _ _ (T.aux_sym_8828 _ hP) (T.aux_sym_8828 _ hP)
  have hQ' : T.aux_sym_6738 (T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivationAlgHomDef_34 D') P)) b
      fun l => inl (derivationAlgHomDef_34 D' (x l)) := T.aux_sym_8828 _ (T.aux_sym_8828 _ hP)
  have hP1 : T.aux_sym_6738 (T.map (derivationAlgHomDef_5 D) (T.map (derivationAlgHomDef_34 D') P)) b
      fun l => inl (derivationAlgHomDef_34 D' (x l)) + inr (inl (D (x l)) + inr (D (D' (x l)))) :=
    aux_lem_19846 T (T.aux_sym_8828 _ (T.aux_sym_8828 _ hP)) (by funext l; ext <;> simp [derivationAlgHomDef_5, eq_of_alg_hom_lem_192, eq_of_derivation_lem_151])
  have hP2 : T.aux_sym_6738 (T.map (aux_decl_498 D') (T.map (derivationAlgHomDef_34 D) P)) b
      fun l => inl (derivationAlgHomDef_34 D' (x l)) + inr (derivationAlgHomDef_34 D' (D (x l))) :=
    aux_lem_19846 T (T.aux_sym_8828 _ (T.aux_sym_8828 _ hP)) (by funext l; ext <;> simp [aux_decl_498, eq_of_alg_hom_lem_192, eq_of_derivation_lem_151])
  have h12 := alg_hom_lem_219 T h0 ht (hc _ b _ _ _ _ hP1 hQ') (hc _ b _ _ _ _ hP2 hQ')
  rw [sub_sub_sub_cancel_right] at h12
  have hX1 : T.aux_sym_6738 (T.map (swap L) (T.map (derivationAlgHomDef_5 D) (T.map (derivationAlgHomDef_34 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D' (x l)) + inr (D (∑ l, aeval x (c a b l) * D' (x l)))) :=
    aux_lem_19846 T (T.aux_sym_8828 _ (T.aux_sym_8828 _ (aux_sym_4717 D')))
      (by funext a; ext <;> simp [aux_eq_lem_133, derivationAlgHomDef_5, eq_of_alg_hom_lem_192, algebraMap_eq_inl'])
  have hX2 : T.aux_sym_6738 (T.map (swap L) (T.map (inlAlgHom k (DualNumber L) (DualNumber L))
      (T.map (derivationAlgHomDef_34 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D' (x l))) :=
    aux_lem_19846 T (T.aux_sym_8828 _ (T.aux_sym_8828 _ (aux_sym_4717 D'))) (by funext a; ext <;> simp [aux_eq_lem_133, algebraMap_eq_inl'])
  have h_step_37558 := aux_lem_19846 T (T.aux_sym_8828 (swap L) (alg_hom_lem_219 T h0 ht hX1 hX2))
    (show _ = fun a => inl (algebraMap k (DualNumber L) (e a)) +
      inr (inr (D (∑ l, aeval x (c a b l) * D' (x l)))) by
        funext a; ext <;> simp [aux_eq_lem_133, algebraMap_eq_inl'])
  rw [map_sub, eq_of_alg_hom_lem_116 T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [aux_eq_lem_133]),
    eq_of_alg_hom_lem_116 T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [aux_eq_lem_133]), T.map_id,
    T.map_id] at h_step_37558
  have h_step_31342 : T.aux_sym_6738 (T.map (aux_decl_498 D') (T.map (derivationAlgHomDef_34 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D (x l)) + inr (D' (∑ l, aeval x (c a b l) * D (x l)))) :=
    aux_lem_19846 T (T.aux_sym_8828 _ (aux_sym_4717 D))
      (by funext a; ext <;> simp [aux_decl_498, eq_of_alg_hom_lem_192, eq_of_derivation_lem_151, algebraMap_eq_inl'])
  have h_step_15949 : T.aux_sym_6738 (T.map (aux_sym_6262 L) (T.map (derivationAlgHomDef_34 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D (x l))) :=
    aux_lem_19846 T (T.aux_sym_8828 _ (aux_sym_4717 D)) (by funext a; ext <;> simp [aux_eq_lem_4927, algebraMap_eq_inl'])
  have hV := alg_hom_lem_219 T h0 ht h_step_37558 (alg_hom_lem_219 T h0 ht h_step_31342 h_step_15949)
  have e1 : T.map (derivationAlgHomDef_5 D) (T.map (inlAlgHom k L L) P) = T.map (aux_sym_6262 L) (T.map (derivationAlgHomDef_34 D) P) := by
    rw [T.map_map, T.map_map, eq_of_derivation_lem_596]
  have e2 : T.map (aux_decl_498 D') (T.map (inlAlgHom k L L) P) =
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivationAlgHomDef_34 D') P) := by
    rw [T.map_map, T.map_map, eq_of_derivation_lem_109]
  have aux_sym_7858 : T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (inlAlgHom k L L) P) =
      T.map (aux_sym_6262 L) (T.map (inlAlgHom k L L) P) := by
    rw [T.map_map, T.map_map, aux_eq_lem_3359]
  have h_step_31441 : T.map (derivationAlgHomDef_5 D) (T.map (derivationAlgHomDef_34 D') P - T.map (inlAlgHom k L L) P) -
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (derivationAlgHomDef_34 D') P - T.map (inlAlgHom k L L) P) -
      (T.map (aux_decl_498 D') (T.map (derivationAlgHomDef_34 D) P - T.map (inlAlgHom k L L) P) -
        T.map (aux_sym_6262 L) (T.map (derivationAlgHomDef_34 D) P - T.map (inlAlgHom k L L) P)) =
      T.map (derivationAlgHomDef_5 D) (T.map (derivationAlgHomDef_34 D') P) - T.map (aux_decl_498 D') (T.map (derivationAlgHomDef_34 D) P) := by
    simp only [map_sub, e1, e2, aux_sym_7858]; abel
  rw [h_step_31441] at hV
  have key := congrArg (fun u => u.snd.snd) (congrFun (aux_eq_lem_8230 T hV h12) a)
  simp only [aeval_eq_of_mvpoly_alg_hom_lem_21] at key
  simp [eq_of_derivation_lem_151, TrivSqZeroExt.snd_sum, Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at key ⊢
  clear * - key
  linear_combination key

end AuxNs3019.AuxNs3294
