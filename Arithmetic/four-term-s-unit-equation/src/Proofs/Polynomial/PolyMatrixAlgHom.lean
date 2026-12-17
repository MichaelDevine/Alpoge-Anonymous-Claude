module

public import Proofs.Measure.MeasurePolyMatrixEq13
public import Proofs.Measure.MeasurePolyZmodDefs
import Proofs.Polynomial.PolyMatrixRingHomEq4

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs560
open aux_sym_10020 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_4567 (u : M.toAuxStruct26.subalgebraDef_25ˣ) {x : M.F} {R : ℕ} (h : AuxNs2652 x R) : AuxNs2652 (aux_decl_795 u x) R := by
  refine ⟨fun a => by rw [aux_eq_lem_7525, aux_eq_lem_7525, ← h.1], ?_, ?_⟩
  · rw [aux_eq_lem_7525, h.2.1]
    exact aux_sym_3844.aux_eq_lem_8229 le_top (aux_eq_lem_3998 u _).ge
  · rw [aux_eq_lem_7525, h.2.2, AuxStruct26.Sub.aux_eq_lem_4588]

theorem nnreal_lem_56 {S : AuxNs2888 M} {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m) (n : ℕ) (l : OnePoint K) :
    AuxNs2652 (((2 * n : ℕ) : ℝ≥0) • S.aux_sym_1808 l) (2 * n * m) := by
  rw [AuxNs2888.aux_sym_1808, ← eq_of_nnreal_lem_425]
  exact aux_lem_4567 _ (hS.aux_lem_5670 n)

theorem aux_eq_lem_14956 (S : AuxNs2888 M) (l : OnePoint K) : aux_sym_2804 (S.aux_sym_1808 l) = aux_sym_2804 S.toAuxStruct56.aux_decl_88 := by
  rw [← sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _), ← aux_sym_2604, ← aux_sym_2604, AuxNs2888.aux_sym_1808, aux_eq_lem_12867]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem eq_of_zmod_finset_lem_17 [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = aux_sym_138 p v) (z : OnePoint K → aux_sym_6424 M)
    (D : AuxStruct29 M C.card) (hg : ∀ v, D.g v = aux_sym_439 (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (aux_sym_138 p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) z (aux_sym_138 p s) = D.aux_sym_228.aux_sym_347 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • aux_sym_138 p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  rw [← aux_eq_lem_11481 p _ z _ γ⁻¹, back]
  refine aux_eq_lem_16461 p _ _ _ D (fun v => (b (C.equivFin.symm v) : OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply, back]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm u).2, rfl⟩, back _⟩
  · simp [AuxStruct29.aux_sym_378, hg, aux_sym_439, aux_sym_283]
  · rw [hz, inv_inv, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem aux_lem_22550 (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → aux_sym_6424 M) (hz : ∀ v ∈ C, ∃ R, AuxNs2652 (z (aux_sym_138 p v)) R) : ∃ D : AuxStruct29 M C.card,
      (∀ v, D.g v = aux_sym_439 (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (aux_sym_138 p (C.equivFin.symm v)) := by
  choose R hR using fun v : Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => aux_sym_439 (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w h => ?_, _, R, hR⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rw [det_eq_lem_43]; exact one_ne_zero
  · simpa [aux_sym_439, hb.eq_iff, Subtype.val_inj, eq_comm] using h

theorem eq_of_nnreal_lem_266 {S : AuxNs2888 M} {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (aux_sym_9131 : auxDef_13083 (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → aux_sym_6424 M} (int : ∀ v ∈ C, ∃ R, AuxNs2652 (z (aux_sym_138 p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.AuxNs99 ((z (aux_sym_138 p v)).step a))
    (hz : ∀ v ∈ C, z' (aux_sym_138 p v) = ((2 * n v : ℕ) : ℝ≥0) • S.aux_sym_1808 (aux_sym_138 p v) ⊞₂ z (aux_sym_138 p v)) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) z' (aux_sym_138 p s) = ((aux_sym_2569 (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.aux_sym_1808 (aux_sym_138 p (polyCoeffEvalDef_11 f g s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) z (aux_sym_138 p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := aux_eq_lem_4125 (algebraMap (ZMod p) K)
  have inj : Function.Injective b := fun v w h => (aux_sym_138 (K := K) p).injective (by
    rw [← show γ • (b v : OnePoint K) = aux_sym_138 p v from hb v, h]; exact hb w)
  obtain ⟨F, G, co, aux_sym_10411, val, max⟩ := aux_lem_2244 (algebraMap (ZMod p) K) aux_sym_9131 γ (fun v => b v) hb
  obtain ⟨D, hg, hD⟩ := aux_lem_22550 p C inj z int
  obtain ⟨D', hg', hD'⟩ := aux_lem_22550 p C inj z' fun v aux_sym_6589 => by
    obtain ⟨R, hR⟩ := int v aux_sym_6589
    exact ⟨_, hz v aux_sym_6589 ▸ (nnreal_lem_56 hS _ _).box hR⟩
  have idx := finset_eq_of_poly_lem (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (aux_sym_138 p)
  have := S.aux_lem_30961 hS D D' (fun v => b (C.equivFin.symm v)) (fun v => aux_sym_138 p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD, hD', hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx, idx]; exact (max F' G' h).trans aux_sym_10411.ge) (b s)
  rw [eq_of_zmod_finset_lem_17 p C hb z D hg hD, eq_of_zmod_finset_lem_17 p C hb z' D' hg' hD', this, idx, val]
  exact congrArg (fun t : ℤ => (t.toNat : ℝ≥0) • _ ⊞₂ _) aux_sym_10411

end aux_sym_4249.aux_sym_1256.AuxNs560
