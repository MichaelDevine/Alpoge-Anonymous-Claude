module
public import Proofs.Derivation.DerivationMvpolySubmodule13

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5208
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ)

def algHomDef_212 (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  algHomDef_150 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
    (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem aux_eq_lem_10975 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    algHomDef_212 (k := k) R s = inl s.fst.fst + inr s.snd.fst := rfl

def aux_sym_100 (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  algHomDef_150 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.fst.snd + s.snd.fst)
    (fun a b => by simp; ring) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem aux_eq_lem_273 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    aux_sym_100 (k := k) R s = inl s.fst.fst + inr (s.fst.snd + s.snd.fst) := rfl

theorem eq_zero_of_alg_hom_lem_5 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e) {R : Type} [CommRing R]
    [Algebra k R] {P : T.aux_sym_3628 (DualNumber R)} (h : T.aux_sym_6738 P o fun a => inl (algebraMap k R (e a))) : P = 0 :=
  aux_eq_lem_11290 T h (alg_hom_lem_40 T h0 _) (by funext a; simp [algebraMap_eq_inl'])

theorem aux_lem_7565 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e) : T.algHomDef_210 o e := by
  intro R _ _ m m' P Q hP hQ
  set Z := T.map (aux_sym_6262 R) P + T.map (inlAlgHom k (DualNumber R) (DualNumber R)) Q
  have h_step_1054 : T.map (fstHom k (DualNumber R) (DualNumber R)) Z = Q := by
    rw [map_add, eq_of_alg_hom_lem_116 T (inlAlgHom k (DualNumber R) (DualNumber R)) _ (AlgHom.id k _) (fun u => rfl), T.map_id,
      eq_of_alg_hom_lem_116 T (aux_sym_6262 R) _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [aux_eq_lem_4927])]
    rw [eq_zero_of_alg_hom_lem_5 T h0 (aux_lem_19846 T (T.aux_sym_8828 _ hP) (by funext a; simp [algebraMap_eq_inl'])), zero_add]
  obtain ⟨z, hz⟩ := exists_of_alg_hom_lem_10 T (fstHom k (DualNumber R) (DualNumber R)) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => aux_lem_8716 hs) Z ⟨_, h_step_1054 ▸ hQ⟩
  have h1 := aux_eq_lem_8230 T (h_step_1054 ▸ T.aux_sym_8828 _ hz) hQ
  have aux_sym_1266 : T.map (algHomDef_212 R) Z = P := by
    rw [map_add, eq_of_alg_hom_lem_116 T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [aux_eq_lem_4927, aux_eq_lem_10975]),
      T.map_id, eq_of_alg_hom_lem_116 T _ _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [aux_eq_lem_10975])]
    rw [eq_zero_of_alg_hom_lem_5 T h0 (aux_lem_19846 T (T.aux_sym_8828 _ hQ) (by funext a; simp [algebraMap_eq_inl'])), add_zero]
  have h2 := aux_eq_lem_8230 T (aux_sym_1266 ▸ T.aux_sym_8828 _ hz) hP
  have hZ2 : T.map (aux_sym_100 R) Z = P + Q := by
    rw [map_add, eq_of_alg_hom_lem_116 T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [aux_eq_lem_4927, aux_eq_lem_273]),
      eq_of_alg_hom_lem_116 T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [aux_eq_lem_273]), T.map_id, T.map_id]
  refine aux_lem_19846 T (hZ2 ▸ T.aux_sym_8828 _ hz) (funext fun a => ?_)
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have aux_sym_1305 : (z a).fst.fst = algebraMap k R (e a) := by
    simpa [aux_eq_lem_10975] using congrArg TrivSqZeroExt.fst e2
  have f1 : (z a).fst.snd = m' a := by simpa using congrArg TrivSqZeroExt.snd e1
  have f2 : (z a).snd.fst = m a := by simpa [aux_eq_lem_10975] using congrArg TrivSqZeroExt.snd e2
  ext
  · simp [aux_eq_lem_273, aux_sym_1305]
  · simp [aux_eq_lem_273, f1, f2, add_comm]

end AuxNs3019.AuxNs3294.AuxNs5208
