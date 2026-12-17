module
public import Proofs.Polynomial.PolyLe2

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R : Type} [CommRing R] {ν : AuxStruct2 R} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {s : AuxNs1294} {ψ φ : Type}
include hG

theorem AuxStruct2.le_of_poly_lem_116 {q : R[X]} (hq : ν.aux_decl_80.size q ≤ G^[i] b) {z : R} (hz : z ∈ coeffDef_19 q) :
    ν.size z ≤ G^[i + 1] b := by
  obtain ⟨k, rfl⟩ := hz
  exact ν.aux_le_lem_10105 hG hq k

theorem AuxStruct2.le_of_poly_lem_114 {q : R[X][Y]} (hq : ν.aux_sym_3472.size q ≤ G^[i] b) {z : R} (hz : z ∈ polyCoeffDef_23 q) :
    ν.size z ≤ G^[i + 2] b := by
  obtain ⟨⟨k, l⟩, rfl⟩ := hz
  exact ν.aux_le_lem_10105 hG (ν.aux_decl_80.aux_le_lem_10105 hG hq l) k

private theorem aux_le_lem_10614 {x : R} {n : ℕ} (hx : ν.size x ≤ G^[i] b) (hn : n ≤ 1) :
    ν.size (x ^ n) ≤ G^[i + 2] b :=
  ν.aux_sym_32 hG (i := i + 1) (hG.up hx (by omega)) (hn.trans hG.aux_sym_95)

theorem aux_sym_10522.AuxNs5898.aux_le_lem_4417 {t : aux_sym_10522 s φ R} {u : AuxNs1848 s R} (ht : t.AuxNs5898 ν (G^[i] b))
    (hu : u.AuxNs5898 ν (G^[i] b)) (c : AuxStruct161 s φ) (f : φ) : ∀ z ∈ t.aux_sym_69 c u f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [aux_sym_10522.aux_sym_69, AuxNs1363.aux_decl_325, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ⟨η, -, ⟨c', hz⟩ | ⟨γ, hz⟩⟩
  · exact hG.up (aux_le_lem_10614 hG hu.aux_sym_4614 (c.aux_sym_4997 f)) (by omega)
  · exact hG.up (AuxStruct2.le_of_poly_lem_114 hG ((ht.table f η).eqn c') hz) (by omega)
  · exact hG.up (AuxStruct2.le_of_poly_lem_116 hG ((ht.table f η).trace γ) hz) (by omega)

theorem AuxNs484.AuxNs5898.aux_le_lem_4417 {P : AuxNs484 R} {u : AuxNs1848 s R} (hP : P.AuxNs5898 ν (G^[i] b))
    (hu : u.AuxNs5898 ν (G^[i] b)) (hs : s.AuxNs5898 (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    ∀ z ∈ P.aux_sym_69 u A e, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  have hE := AuxNs1848.AuxNs5898.aux_le_lem_1197 hG hu hs A
  simp only [AuxNs484.aux_sym_69, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, or_assoc] at hz
  rcases hz with rfl | h | h | h | h | h | h | h | h | ⟨k, h⟩
  · exact hG.up hu.U (by omega)
  · exact hG.up (AuxStruct2.le_of_poly_lem_114 hG hE h) (by omega)
  · exact hG.up (AuxStruct2.le_of_poly_lem_114 hG hP.num h) (by omega)
  · exact hG.up (AuxStruct2.le_of_poly_lem_114 hG hP.den h) (by omega)
  · exact hG.up (AuxStruct2.le_of_poly_lem_114 hG hP.fld_2484 h) (by omega)
  · exact hG.up (AuxStruct2.le_of_poly_lem_114 hG hP.fld_918 h) (by omega)
  · exact hG.up (AuxStruct2.le_of_poly_lem_116 hG hP.poly h) (by omega)
  · exact hG.up (AuxStruct2.le_of_poly_lem_116 hG hP.inverse h) (by omega)
  · have hN := ν.aux_decl_80.aux_sym_32 hG (i := i + 2) (AuxNs484.AuxNs5898.aux_le_lem_363 hG hP) (hG.up he (by omega))
    exact hG.up (AuxStruct2.le_of_poly_lem_116 hG hN h) (by omega)
  · have hM := ν.aux_decl_80.aux_le_lem_7101 hG (AuxNs1848.AuxNs5898.aux_le_lem_2444 hG hu hs A (s.basis k)) hE
    exact hG.up (AuxStruct2.le_of_poly_lem_114 hG hM h) (by omega)

theorem AuxNs1784.AuxNs5898.aux_le_lem_4417 {t : AuxNs1784 s φ R} (ht : t.AuxNs5898 ν (G^[i] b)) (c : AuxNs6733 s φ) (f : φ) :
    ∀ z ∈ t.aux_sym_69 c f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [AuxNs1784.aux_sym_69, Set.mem_union, Set.mem_range] at hz
  rcases hz with (hz | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact aux_sym_10522.AuxNs5898.aux_le_lem_4417 hG ht.classes ht.base c.toAuxStruct161 f z hz
  · exact hG.up (ht.quotient f a) (by omega)
  · exact hG.up (ht.matrix f a) (by omega)

theorem AuxNs1784.AuxNs5898.aux_le_lem_9002 {t : AuxNs1784 s φ R} (ht : t.AuxNs5898 ν (G^[i] b)) (c : AuxNs6733 s φ) (f : φ) :
    ν.size (t.aux_sym_199 c f) ≤ G^[i + 3] b :=
  ν.aux_sym_351 hG (i := i + 2) (hG.up ht.base.aux_sym_7085 (by omega)) (aux_le_lem_10614 hG ht.base.aux_sym_4614 (c.aux_sym_4997 f))

theorem AuxNs4206.AuxNs5898.aux_le_lem_6633 {t : AuxNs4206 s ψ φ R} (ht : t.AuxNs5898 ν (G^[i] b)) (c : AuxNs4972 s ψ φ) (f : φ) :
    ν.size (t.small c f) ≤ G^[i] b :=
  ν.aux_le_lem_6902 hG ht.base.U ht.base.aux_sym_7085

theorem AuxNs4206.AuxNs5898.aux_le_lem_4417 {t : AuxNs4206 s ψ φ R} (ht : t.AuxNs5898 ν (G^[i] b)) (hs : s.AuxNs5898 (G^[i] b))
    {c : AuxNs4972 s ψ φ} (hc : c.AuxNs5898 (G^[i] b)) (f : ψ ⊕ φ) : ∀ z ∈ t.aux_sym_69 c f, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  rcases f with f | f
  · exact AuxNs484.AuxNs5898.aux_le_lem_4417 hG (ht.pair f) ht.base hs (c.first f) hc.power z hz
  · simp only [AuxNs4206.aux_sym_69, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range, or_assoc] at hz
    rcases hz with rfl | h | ⟨q, -, rfl⟩ | ⟨⟨k, l⟩, rfl⟩ | ⟨⟨k, l⟩, rfl⟩
    · exact hG.up (AuxNs4206.AuxNs5898.aux_le_lem_6633 hG ht c f) (by omega)
    · exact hG.up (aux_sym_10522.AuxNs5898.aux_le_lem_4417 hG ht.classes ht.base c.toAuxStruct161 f z h) (by omega)
    · exact hG.up (AuxNs1848.AuxNs5898.aux_le_lem_6667 hG ht.base q) (by omega)
    · exact hG.up (ht.part f k l) (by omega)
    · exact hG.up (ht.fld_1917 f k l) (by omega)

theorem AuxNs4206.AuxNs5898.aux_le_lem_9002 {t : AuxNs4206 s ψ φ R} (ht : t.AuxNs5898 ν (G^[i] b)) (c : AuxNs4972 s ψ φ)
    (f : ψ ⊕ φ) : ν.size (t.aux_sym_199 c f) ≤ G^[i + 3] b := by
  rcases f with f | f
  · exact hG.up ht.base.aux_sym_7085 (by omega)
  · have h₁ : ν.size (t.auxDef_5467 c f) ≤ G^[i + 2] b := hG.up (ν.aux_le_lem_6902 hG ht.base.aux_sym_7085 ht.base.U) (by omega)
    exact ν.aux_sym_351 hG (i := i + 2) h₁ (aux_le_lem_10614 hG ht.base.aux_sym_4614 (c.aux_sym_4997 f))

end aux_sym_5167.aux_sym_3096
