module
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Polynomial.PolyTraceRingHom4
public import Proofs.IntermediateField.IntermediateFieldPolyTrace6
import all Proofs.IntermediateField.IntermediateFieldPolyTrace6

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module aux_sym_5167.V.aux_sym_7037
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {φ A : Type} [CommRing A] {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
include hG

theorem aux_sym_10522.AuxNs5487.trace_prime_le_lem {u : AuxNs1848 s A} {t : aux_sym_10522 s φ A} {c : AuxStruct161 s φ}
    (hu : u.AuxNs5487) (ht : t.AuxNs5487 c u) (aux_sym_8921 : t.AuxNs5898 (auxDef_12916 A) (G^[i] b)) :
    ∃ D ≤ G^[i + 5] b, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : auxDef_12251 s.σ.g → ℕ,
      ∃ Q ∈ AuxNs150.polySubmoduleCoeffDef (auxDef_1566 p (t.aux_sym_69 c u f)) (D * (∑ l, β l + 1)),
        ∀ (x : AuxNs2342 p A) (C : aux_decl_720 (u.ringHomDef_94 x.aux_sym_269).core),
          Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮(u.ringHomDef_94 x.aux_sym_269).auxDef_5747 C η⟯ C.K
              (∏ l, (u.ringHomDef_94 x.aux_sym_269).aux_decl_524 C ((t.ringHomDef_94 x.aux_sym_269).scale f) η l ^ β l) =
            aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) ((u.ringHomDef_94 x.aux_sym_269).auxDef_5747 C η))
              (Q.map (Pi.evalRingHom (fun _ => aux_sym_1256.aux_sym_7932 p) x)) := by
  classical
  set B := G^[i + 1] b with hB
  have hB₁ : ∀ f η c k, (((t.table f η).χ c).coeff k).natDegree ≤ B := fun f η c k =>
    (poly_eq_lem_38 _).symm.trans_le (AuxStruct2.aux_le_lem_10105 (auxDef_12916 A).aux_decl_80 hG ((aux_sym_8921.table f η).eqn c) k)
  have hB₂ : ∀ f η γ, ((t.table f η).τ γ).natDegree ≤ B := fun f η γ =>
    hG.up ((poly_eq_lem_38 _).symm.trans_le ((aux_sym_8921.table f η).trace γ)) (by omega)
  have hD : 1 + (B + B) ≤ G^[i + 5] b := by
    have h₂ : B + B ≤ G^[i + 2] b := hG.aux_sym_266 (i := i + 1) le_rfl le_rfl
    have h₃ : B + B + 1 ≤ G^[i + 3] b := hG.aux_le_lem_105 (i := i + 2) h₂
    exact hG.up (i := i + 3) (by omega) (by omega)
  refine ⟨1 + (B + B), hD, fun p _ f η hη β => ?_⟩
  have aux_sym_5944 : (t.table f η).aux_decl_325 ⊆ t.aux_sym_69 c u f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have h_step_35614 := ht f η hη
  have hn := s.aux_lem_12650 η
  obtain ⟨Q, hQ, h_step_52439⟩ := trace_ring_hom_eq_zero_of_poly_lem ((submoduleDef_138 p (t.aux_sym_69 c u f)).polyCoeffDef_37 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (aux_decl_236 p)))
    (τ := fun γ => ((t.table f η).τ γ).map (aux_decl_236 p))
    (c₀ := ((1 + (B + B) : ℕ) : ℤ)) (c₁ := ((1 + (B + B) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (h_step_35614.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (h_step_35614.monic c).2)
    (fun c k _ => by
      rw [coeff_map, coe_mapRingHom]
      exact mem_of_poly_prime_lem_3 (hB₁ f η c k) (by push_cast; omega)
        fun e => aux_sym_5944 (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, k), rfl⟩⟩)))
    (fun γ => mem_of_poly_prime_lem_3 (hB₂ f η γ) (by push_cast; omega)
      fun e => aux_sym_5944 (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((submoduleDef_138 p (t.aux_sym_69 c u f)).polyCoeffDef_37 1).F ((1 + (B + B)) * (∑ l, β l + 1) : ℕ) 0 :=
    ((submoduleDef_138 p (t.aux_sym_69 c u f)).polyCoeffDef_37 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, mem_of_prime_lem_60 hQ', fun x C => ?_⟩
  have aux_sym_398 : (Pi.evalRingHom (fun _ => aux_sym_1256.aux_sym_7932 p) x).comp (aux_decl_236 p) = x.aux_sym_269 :=
    RingHom.ext fun _ => rfl
  have hu' : (u.ringHomDef_94 x.aux_sym_269).AuxNs5487 := AuxNs1848.AuxNs5487.map (f := x.aux_sym_269) hu
  have hh := AuxNs1848.AuxNs5487.aux_lem_15905 (C := C) hu' (ht.map hu x.aux_sym_269 f η hη)
  refine h_step_52439 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, aux_sym_398]
    exact hh.eqn c'
  · rw [Polynomial.map_map, aux_sym_398]
    exact hh.trace γ

end aux_sym_5167.aux_sym_3096
