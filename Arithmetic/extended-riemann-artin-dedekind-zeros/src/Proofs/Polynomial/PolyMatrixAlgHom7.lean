module
public import Proofs.Measure.MeasurePolyMatrix15
public import Proofs.Measure.MeasurePolyZmodDefs2
import Proofs.Polynomial.PolyMatrixRingHomEq11

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs560
open aux_sym_10020 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_4567 (u : M.toAuxStruct26.subalgebraDef_25ˣ) {x : M.F} {R : ℕ} (h : AuxNs2652 x R) : AuxNs2652 (aux_decl_795 u x) R := by
  obtain ⟨hint, htop, hbot⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [aux_eq_lem_7525, aux_eq_lem_7525, hint a]
  · rw [aux_eq_lem_7525, htop]
    exact aux_sym_3844.aux_eq_lem_8229 le_top (aux_eq_lem_3998 u _).ge
  · rw [aux_eq_lem_7525, hbot, AuxStruct26.Sub.aux_eq_lem_4588]

theorem nnreal_lem_56 {S : AuxNs2888 M} {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m) (n : ℕ) (l : OnePoint K) :
    AuxNs2652 (((2 * n : ℕ) : ℝ≥0) • S.aux_sym_1808 l) (2 * n * m) := by
  rw [AuxNs2888.aux_sym_1808, ← eq_of_nnreal_lem_425]
  exact aux_lem_4567 _ (hS.aux_lem_5670 n)

theorem aux_eq_lem_14956 (S : AuxNs2888 M) (l : OnePoint K) : aux_sym_2804 (S.aux_sym_1808 l) = aux_sym_2804 S.toAuxStruct56.aux_decl_88 := by
  have h := aux_eq_lem_12867 (S.ρ (auxDef_7944 l)) S.toAuxStruct56.aux_decl_88 S.toAuxStruct56.aux_decl_88
  rw [aux_sym_2604, aux_sym_2604] at h
  exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem eq_of_zmod_finset_lem_17 [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = aux_sym_138 p v) (z : OnePoint K → aux_sym_6424 M)
    (D : AuxStruct29 M C.card) (hg : ∀ v, D.g v = aux_sym_439 (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (aux_sym_138 p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) z (aux_sym_138 p s) = D.aux_sym_228.aux_sym_347 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • aux_sym_138 (K := K) p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  have key := aux_eq_lem_11481 (p := p) (N := (C.map (aux_sym_138 p)).image (γ⁻¹ • ·)) (z := fun v => z (γ • v))
    (s := ((b s : K) : OnePoint K)) γ
  simp only [Finset.image_image, Function.comp_def, smul_inv_smul, Finset.image_id', hb] at key
  rw [key, aux_eq_lem_16461 (p := p) (D := D) (nd := fun v => (b (C.equivFin.symm v) : OnePoint K))]
  · rfl
  · intro w
    simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨v, aux_sym_6589, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨v, aux_sym_6589⟩, by simp [back]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm i).2, rfl⟩, back _⟩
  · intro v
    simp [AuxStruct29.aux_sym_378, hg, aux_sym_439, aux_sym_283]
  · intro v
    simp [hz, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem aux_lem_22550 (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → aux_sym_6424 M) (hz : ∀ v ∈ C, ∃ R, AuxNs2652 (z (aux_sym_138 p v)) R) : ∃ D : AuxStruct29 M C.card,
      (∀ v, D.g v = aux_sym_439 (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (aux_sym_138 p (C.equivFin.symm v)) := by
  choose! R hR using hz
  refine ⟨⟨fun v => aux_sym_439 (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w hvw => ?_,
    fun v => z (aux_sym_138 p (C.equivFin.symm v)), fun v => R (C.equivFin.symm v),
    fun v => hR _ (C.equivFin.symm v).2⟩, fun _ => rfl, fun _ => rfl⟩
  · simp [aux_sym_439, Matrix.det_fin_two]
  · intro h
    apply hb.ne fun e => hvw (C.equivFin.symm.injective (Subtype.ext e))
    simpa [aux_sym_439] using h.symm

theorem eq_of_nnreal_lem_266 {S : AuxNs2888 M} {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (aux_sym_9131 : auxDef_13083 (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → aux_sym_6424 M} (int : ∀ v ∈ C, ∃ R, AuxNs2652 (z (aux_sym_138 p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.AuxNs99 ((z (aux_sym_138 p v)).step a))
    (hz : ∀ v ∈ C, z' (aux_sym_138 p v) = ((2 * n v : ℕ) : ℝ≥0) • S.aux_sym_1808 (aux_sym_138 p v) ⊞₂ z (aux_sym_138 p v)) (s : OnePoint (ZMod p)) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) z' (aux_sym_138 p s) = ((aux_sym_2569 (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.aux_sym_1808 (aux_sym_138 p (polyCoeffEvalDef_11 f g s)) ⊞₂ aux_sym_10283 p (C.map (aux_sym_138 p)) z (aux_sym_138 p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := aux_eq_lem_4125 (algebraMap (ZMod p) K)
  have hb' : ∀ v, γ • (b v : OnePoint K) = aux_sym_138 p v := hb
  have h_step_53929 : Function.Injective b := fun v w h => (aux_sym_138 p).injective (by rw [← hb', ← hb', h])
  have aux_sym_3811 : ∀ v ∈ C, ∃ R, AuxNs2652 (z' (aux_sym_138 p v)) R := fun v aux_sym_6589 => by
    obtain ⟨R, hR⟩ := int v aux_sym_6589
    rw [hz v aux_sym_6589]
    exact ⟨_, (nnreal_lem_56 hS (n v) _).box hR⟩
  obtain ⟨D, hg, h_step_11302⟩ := aux_lem_22550 p C h_step_53929 z int
  obtain ⟨D', hg', h_step_41584⟩ := aux_lem_22550 p C h_step_53929 z' aux_sym_3811
  obtain ⟨F, G, hFG, aux_sym_3898, aux_sym_1515, h_step_6270⟩ :=
    aux_lem_2244 (algebraMap (ZMod p) K) aux_sym_9131 γ (fun v => (b v : OnePoint K)) hb
  have aux_sym_8683 : ∀ v, aux_sym_138 (K := K) p v = v.map (algebraMap (ZMod p) K) := fun _ => rfl
  have aux_sym_1669 := fun F' G' : K[X] => finset_eq_of_poly_lem (fun v => 2 * n v) C (fun v => (b v : OnePoint K))
      (fun v => v.map (algebraMap (ZMod p) K)) F' G'
  have key := AuxNs2888.aux_lem_30961 S hS D D' (fun v => b (C.equivFin.symm v))
    (fun v => (C.equivFin.symm v : OnePoint (ZMod p)).map (algebraMap (ZMod p) K))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v a => by rw [h_step_11302]; exact hy _ (C.equivFin.symm v).2 a)
    (fun v => by rw [h_step_41584, h_step_11302, ← aux_sym_8683]; exact hz _ (C.equivFin.symm v).2) hFG
    (fun f' g' h => by rw [aux_sym_1669, aux_sym_1669, aux_sym_3898]; exact h_step_6270 f' g' h) (b s)
  rw [eq_of_zmod_finset_lem_17 p C hb' z' D' hg' h_step_41584 s, eq_of_zmod_finset_lem_17 p C hb' z D hg h_step_11302 s, key, aux_sym_1669, aux_sym_3898, aux_sym_1515, aux_sym_8683]

end aux_sym_4249.aux_sym_1256.AuxNs560
