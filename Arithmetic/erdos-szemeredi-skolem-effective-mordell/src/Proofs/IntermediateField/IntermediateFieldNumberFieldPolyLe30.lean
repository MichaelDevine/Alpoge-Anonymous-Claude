module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly29
public import Proofs.Polynomial.PolyTraceRingHom4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq18
import all Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq18

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {Ω : Type} {ψ φ : Type}

private theorem AuxNs4972.aux_le_lem_6947 (hG : aux_sym_8606 G) {R : Type} [Field R] {ν : AuxStruct2 R} {c : AuxNs4972 s ψ φ}
    (hs : s.AuxNs5898 b) (hc : c.AuxNs5898 b) {q : R} (hq : ν.size q ≤ b) (h_step_42409 : ν.size q⁻¹ ≤ b) (f : φ)
    (j : auxDef_12251 s.σ.g) : ν.size (c.aux_sym_226 q q⁻¹ f j) ≤ G^[5] b := by
  rcases j with j | (_ | _)
  · have h_step_21241 : 8 * (8 * s.σ.g - 8) ≤ G^[4] b :=
      hG.aux_sym_351 (hG.aux_le_lem_107 (i := 1) (by norm_num)) (aux_le_lem_5056 hG (i := 0) hs.model.aux_sym_2928)
    have he : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.aux_sym_4997 f)).trans (by rw [mul_one]; exact h_step_21241)
    have hA : c.A * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.aux_sym_4997 f)).trans (by rw [mul_one]; exact hG.aux_sym_224 4 hc.aux_sym_930)
    simp only [AuxNs4972.aux_sym_226]
    exact ν.aux_le_lem_6902 hG (ν.aux_sym_32 hG (hG.aux_sym_224 4 hq) he) (ν.aux_sym_32 hG (hG.aux_sym_224 4 h_step_42409) hA)
  · exact ν.aux_le_lem_111 hG
  · exact ν.aux_sym_95 hG

private theorem AuxNs1363.aux_le_lem_920 (hG : aux_sym_8606 G) {R : Type} [CommRing R] {ν : AuxStruct2 R} {κ : Type}
    {N i : ℕ} {t : AuxNs1363 κ N R} (ht : t.AuxNs5898 ν (G^[i] b)) {z : R} (hz : z ∈ t.aux_decl_325) :
    ν.size z ≤ G^[i + 2] b := by
  rcases hz with hz | hz
  · obtain ⟨c, ⟨k, l⟩, rfl⟩ := Set.mem_iUnion.1 hz
    exact ν.aux_le_lem_10105 hG (ν.aux_decl_80.aux_le_lem_10105 hG (ht.eqn c) l) k
  · obtain ⟨γ, k, rfl⟩ := Set.mem_iUnion.1 hz
    exact hG.up (ν.aux_le_lem_10105 hG (ht.trace γ) k) (by omega)

theorem AuxNs3311.AuxNs6870.aux_lem_23 {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
    {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {c : AuxNs4972 s ψ φ} {lam : auxDef_13761 s.σ.g → ℝ}
    {B J : ℝ} (F : C.AuxNs6870 c lam B) (hB : 0 ≤ B) (aux_sym_5952 : B ≤ J) :
    (auxDef_6454 X.F J).size (F.U : X.F) ≤ 1 ∧ (auxDef_6454 X.F J).size (F.q : X.F) ≤ 1 := by
  have h_step_29197 : B ≤ ((1 : ℕ) : ℝ) * max 1 J := by rw [Nat.cast_one, one_mul]; exact aux_sym_5952.trans (le_max_right _ _)
  exact ⟨le_of_log_lem_9 ((F.aux_sym_4943 hB).trans h_step_29197), le_of_log_lem_9 (F.aux_sym_1894.trans h_step_29197)⟩

theorem AuxNs3311.AuxNs6.aux_lem_23 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (hd : d ≤ b) {V : AuxNs1083 hT s d Ω}
    (hV : V.AuxNs5898 b) {c : AuxNs4972 s ψ φ} (hc : c.AuxNs5898 b) {o : Ω} {U q : ℕ} {t : AuxNs4206 s ψ φ (V.X o).F}
    (ht : (V.C o).AuxNs6 c (V.f o) U q t) (hU : (auxDef_6454 (V.X o).F (V.J o)).size (U : (V.X o).F) ≤ b)
    (hq : (auxDef_6454 (V.X o).F (V.J o)).size (q : (V.X o).F) ≤ b) :
    t.classes.AuxNs5898 (auxDef_12916 _) (aux_sym_1727^[7] G b) ∧
      (∀ f, ∀ z ∈ t.aux_sym_69 c (.inr f), (auxDef_6454 (V.X o).F (V.J o)).size z ≤ aux_sym_1727^[7] G b) ∧
      ∀ f, (auxDef_6454 (V.X o).F (V.J o)).size (t.aux_sym_199 c f) ≤ aux_sym_1727^[7] G b := by
  set ν := auxDef_6454 (V.X o).F (V.J o) with hν
  have hH : aux_sym_8606 (aux_sym_1727^[6] G) := hG.aux_sym_9103 6
  have h_step_42409 : ν.size (q : (V.X o).F)⁻¹ ≤ b := by rw [hν, aux_eq_lem_3499]; exact hq
  have h_step_53896 : b ≤ (aux_sym_1727^[6] G)^[5] b := hH.aux_sym_224 5 le_rfl
  have h_step_24489 : ∀ f η, (t.classes.table f η).AuxNs5898 ν ((aux_sym_1727^[6] G)^[6] b) := fun f η =>
    (AuxNs1083.AuxNs5898.aux_decl_225 hG (hs.mono h_step_53896) (hd.trans h_step_53896) (hV.mono h_step_53896) o η
      (fun j => AuxNs4972.aux_le_lem_6947 hH hs hc hq h_step_42409 f j) (ht.canonical f η)).mono
      (hG.aux_le_lem_10429 le_rfl le_rfl)
  have h_step_41736 : ∀ f, ν.size (t.small c f) ≤ (aux_sym_1727^[6] G)^[0] b := fun f => by
    rw [AuxNs4206.small]
    split_ifs
    · rw [ht.U_eq]; exact hU
    · rw [ht.fld_1335, hν, aux_eq_lem_3499]; exact hU
  have h_step_17095 : ∀ f, ν.size (t.auxDef_5467 c f) ≤ (aux_sym_1727^[6] G)^[0] b := fun f => by
    rw [AuxNs4206.auxDef_5467]
    split_ifs
    · rw [ht.fld_1335, hν, aux_eq_lem_3499]; exact hU
    · rw [ht.U_eq]; exact hU
  have h_step_16333 : ∀ f, ν.size (t.base.aux_sym_4614 ^ c.ε f) ≤ (aux_sym_1727^[6] G)^[2] b := fun f => by
    rw [ht.fld_2010]
    exact ν.aux_sym_32 hH (hH.aux_sym_224 1 h_step_42409) ((c.aux_sym_4997 f).trans (hH.aux_sym_95 (i := 0)))
  have ha : ∀ k, ν.size ((V.C o).a k) ≤ (aux_sym_1727^[6] G)^[0] b := fun k => hV.aux_sym_3527.value o k
  have aux_sym_11019 : ∀ f j k, ν.size (t.part f j k) ≤ (aux_sym_1727^[6] G)^[3] b := fun f j k => by
    rw [ht.aux_sym_760, auxDef_12258]
    refine (aux_le_lem_1397 _ _).trans (hH.aux_sym_266 ?_ ?_)
    · exact ν.aux_sym_351 hH (ν.aux_lem_490 hH (ha k) (ha j)) (ν.aux_sym_32 hH (h_step_41736 f) (hc.raise f j k))
    · exact hH.up (ν.aux_sym_32 hH (h_step_41736 f) (hc.lower f j k)) (by omega)
  refine ⟨⟨fun f j => aux_le_lem_10174 _, fun f η => (h_step_24489 f η).aux_sym_327.mono (hG.aux_le_lem_2422 (by norm_num) le_rfl)⟩,
    fun f z hz => hG.aux_le_lem_2422 (n := 8) (by norm_num) ?_, fun f => hG.aux_le_lem_2422 (n := 8) (by norm_num) ?_⟩
  · rcases hz with rfl | ((((rfl | hz) | ⟨r, hr, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · exact hH.up (h_step_41736 f) (by omega)
    · exact hH.up (h_step_16333 f) (by omega)
    · obtain ⟨η, hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
      exact AuxNs1363.aux_le_lem_920 hH (h_step_24489 f η) hz
    · have hinv := eq_inv_of_mul_eq_one_right (ht.aux_sym_4495.aux_sym_4513.branch.inverse _ _ (c.ne_of_mem f r hr))
      have aux_sym_6589 : ∀ k, ν.size (t.base.aux_sym_42 k) ≤ (aux_sym_1727^[6] G)^[0] b := fun k => by
        rw [ht.aux_sym_4495.value]; exact ha k
      rw [AuxNs1848.aux_sym_177, hinv]
      refine hH.up (ν.aux_sym_351 hH (ν.aux_lem_490 hH (aux_sym_6589 _) (aux_sym_6589 _)) ?_) (by omega)
      rw [hν, aux_eq_lem_3499]
      exact ν.aux_lem_490 hH (aux_sym_6589 _) (aux_sym_6589 _)
    · exact hH.up (aux_sym_11019 f j k) (by omega)
    · show ν.size (t.fld_1917 f j k) ≤ _
      rw [ht.fld_1912]
      exact hH.up ((aux_le_lem_1397 _ _).trans (hH.aux_sym_266 (hH.up (h_step_41736 f) (by omega)) (aux_sym_11019 f j k)))
        (by omega)
  · rcases f with p | f
    · show ν.size t.base.aux_sym_7085 ≤ _
      rw [ht.fld_1335, hν, aux_eq_lem_3499]
      exact hH.aux_sym_224 8 hU
    · exact hH.up (ν.aux_sym_351 hH (hH.up (h_step_17095 f) (by omega)) (h_step_16333 f)) (by omega)

end aux_sym_5167.aux_sym_3096
