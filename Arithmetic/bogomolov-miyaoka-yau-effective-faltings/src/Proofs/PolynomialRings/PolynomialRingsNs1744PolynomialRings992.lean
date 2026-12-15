module
public import Proofs.MatrixLinear.PolynomialRingsNs1744MatrixLinear838

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1744
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)

def polynomialRingsDef_992 (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  matrixLinearDef_838 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
    (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem polynomial_rings_prop_lem_1340 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    polynomialRingsDef_992 (k := k) R s = inl s.fst.fst + inr s.snd.fst := rfl

def contradiction_of_plaquette_and_expander_routing (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  matrixLinearDef_838 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.fst.snd + s.snd.fst)
    (fun a b => by simp; ring) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem polynomial_rings_prop_lem_24 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    contradiction_of_plaquette_and_expander_routing (k := k) R s = inl s.fst.fst + inr (s.fst.snd + s.snd.fst) := rfl

theorem polynomial_rings_eq_zero_lem_60 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e) {R : Type} [CommRing R]
    [Algebra k R] {P : T.ArtinGaloisNs1088 (DualNumber R)} (h : T.ArtinGaloisNs1958 P o fun a => inl (algebraMap k R (e a))) : P = 0 :=
  polynomial_rings_eq_lem_5064 T h (matrix_linear_eq_lem_2198 T h0 _) (by funext a; simp [algebraMap_eq_inl'])

theorem polynomial_rings_eq_lem_1612 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e) : T.PolynomialRingsStruct366 o e := by
  intro R _ _ m m' P Q hP hQ
  set Z := T.map (ncard_abs_lt_of_card_lem R) P + T.map (inlAlgHom k (DualNumber R) (DualNumber R)) Q
  have h_diff_hyp : T.map (fstHom k (DualNumber R) (DualNumber R)) Z = Q := by
    rw [map_add, matrix_linear_eq_lem_5392 T (inlAlgHom k (DualNumber R) (DualNumber R)) _ (AlgHom.id k _) (fun u => rfl), T.map_id,
      matrix_linear_eq_lem_5392 T (ncard_abs_lt_of_card_lem R) _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [matrix_linear_prop_lem_712])]
    rw [polynomial_rings_eq_zero_lem_60 T h0 (tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ hP) (by funext a; simp [algebraMap_eq_inl'])), zero_add]
  obtain ⟨z, hz⟩ := matrix_linear_exists_of_surj_lem_6 T (fstHom k (DualNumber R) (DualNumber R)) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => matrix_linear_prop_lem_616 hs) Z ⟨_, h_diff_hyp ▸ hQ⟩
  have h1 := matrix_linear_eq_lem_7070 T (h_diff_hyp ▸ T.abelian_heights_iff_lem_144 _ hz) hQ
  have val_fld_588 : T.map (polynomialRingsDef_992 R) Z = P := by
    rw [map_add, matrix_linear_eq_lem_5392 T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [matrix_linear_prop_lem_712, polynomial_rings_prop_lem_1340]),
      T.map_id, matrix_linear_eq_lem_5392 T _ _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [polynomial_rings_prop_lem_1340])]
    rw [polynomial_rings_eq_zero_lem_60 T h0 (tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ hQ) (by funext a; simp [algebraMap_eq_inl'])), add_zero]
  have h2 := matrix_linear_eq_lem_7070 T (val_fld_588 ▸ T.abelian_heights_iff_lem_144 _ hz) hP
  have hZ2 : T.map (contradiction_of_plaquette_and_expander_routing R) Z = P + Q := by
    rw [map_add, matrix_linear_eq_lem_5392 T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [matrix_linear_prop_lem_712, polynomial_rings_prop_lem_24]),
      matrix_linear_eq_lem_5392 T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [polynomial_rings_prop_lem_24]), T.map_id, T.map_id]
  refine tensor_liouville_eq_lem_584 T (hZ2 ▸ T.abelian_heights_iff_lem_144 _ hz) (funext fun a => ?_)
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have linear_recurrence_eq_lem_96 : (z a).fst.fst = algebraMap k R (e a) := by
    simpa [polynomial_rings_prop_lem_1340] using congrArg TrivSqZeroExt.fst e2
  have f1 : (z a).fst.snd = m' a := by simpa using congrArg TrivSqZeroExt.snd e1
  have f2 : (z a).snd.fst = m a := by simpa [polynomial_rings_prop_lem_1340] using congrArg TrivSqZeroExt.snd e2
  ext
  · simp [polynomial_rings_prop_lem_24, linear_recurrence_eq_lem_96]
  · simp [polynomial_rings_prop_lem_24, f1, f2, add_comm]

end Corollaries.LogCotangent.PolynomialRingsNs1744
