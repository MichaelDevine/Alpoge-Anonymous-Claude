module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleDefs2
public import Proofs.Polynomial.PolyRingHomSubringEq2
public import Proofs.WittVector.WittSubmoduleRingHom
public import Proofs.IntermediateField.IntermediateFieldPolyTraceEq9

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {φ A : Type} [CommRing A]

def auxDef_1566 (p : ℕ) [Fact p.Prime] (Z : Set A) : AuxNs150.AuxNs2057 (aux_sym_1256.aux_sym_7932 p) (primeDef_94 p A) where
  level := submoduleDef_114 p Z
  mono _ _ h := aux_lem_8859 subset_rfl h
  one_mem := aux_mem_lem_2056
  mul_mem := aux_mem_lem_1003

private lemma mem_of_prime_lem_58 {p : ℕ} [Fact p.Prime] {Z : Set A} {a : A} (ha : a ∈ Z) :
    aux_decl_236 p a ∈ (submoduleDef_138 p Z).F 1 0 := by
  have h := (aux_iff_lem_211 (p := p) (Z := Z) (a := 1) (b := 0)).2 (by simpa using aux_mem_lem_2674 (p := p) ha)
  simpa using h

private lemma mem_of_poly_prime_lem_3 {p : ℕ} [Fact p.Prime] {Z : Set A} {q : A[X]} {B : ℕ} {a : ℤ}
    (hq : q.natDegree ≤ B) (ha : 1 + (B : ℤ) ≤ a) (aux_sym_5944 : ∀ e, q.coeff e ∈ Z) :
    q.map (aux_decl_236 p) ∈ ((submoduleDef_138 p Z).polyCoeffDef_37 1).F a 0 := by
  refine ((submoduleDef_138 p Z).polyCoeffDef_37 1).mono (by push_cast; omega) le_rfl
    ((submoduleDef_138 p Z).mem_of_poly_coeff_lem_5 1 (a := 1) (b := 0) (n := B) (natDegree_map_le.trans hq) fun e => ?_)
  rw [coeff_map]
  exact mem_of_prime_lem_58 (aux_sym_5944 e)

private lemma mem_of_prime_lem_60 {p : ℕ} [Fact p.Prime] {Z : Set A} {Q : (primeDef_94 p A)[X]} {n : ℕ}
    (hQ : Q ∈ ((submoduleDef_138 p Z).polyCoeffDef_37 1).F n 0) : Q ∈ AuxNs150.polySubmoduleCoeffDef (auxDef_1566 p Z) n := by
  intro j
  refine ⟨fun hj => ?_, fun hj => (submoduleDef_138 p Z).eq_zero_of_neg (by omega) (hQ j)⟩
  have h := hQ j
  have he : (n : ℤ) - ((1 : ℕ) : ℤ) * j = ((n - j : ℕ) : ℤ) := by push_cast [Nat.cast_sub hj]; ring
  rw [he, aux_iff_lem_211] at h
  have h' : Q.coeff j ∈ submoduleDef_114 p Z (n - j) := by simpa using h
  exact h'

theorem aux_sym_10522.AuxNs5487.sum_lem_68 [Finite φ] {b : AuxNs1848 s A} {t : aux_sym_10522 s φ A}
    {c : AuxStruct161 s φ} (hb : b.AuxNs5487) (ht : t.AuxNs5487 c b) :
    ∃ D : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : auxDef_12251 s.σ.g → ℕ,
      ∃ Q ∈ AuxNs150.polySubmoduleCoeffDef (auxDef_1566 p (t.aux_sym_69 c b f)) (D * (∑ i, β i + 1)),
        ∀ (x : AuxNs2342 p A) (C : aux_decl_720 (b.ringHomDef_94 x.aux_sym_269).core),
          Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮(b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C η⟯ C.K
              (∏ i, (b.ringHomDef_94 x.aux_sym_269).aux_decl_524 C ((t.ringHomDef_94 x.aux_sym_269).scale f) η i ^ β i) =
            aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) ((b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C η))
              (Q.map (Pi.evalRingHom (fun _ => aux_sym_1256.aux_sym_7932 p) x)) := by
  classical
  obtain ⟨B₁, hB₁⟩ := (Set.finite_range fun v : φ × s.auxDef_1933 × auxDef_12251 s.σ.g × Fin s.auxDef_3911 =>
    (((t.table v.1 v.2.1).χ v.2.2.1).coeff v.2.2.2).natDegree).bddAbove
  obtain ⟨B₂, hB₂⟩ := (Set.finite_range fun v : φ × s.auxDef_1933 × (auxDef_12251 s.σ.g → Fin s.auxDef_3911) =>
    ((t.table v.1 v.2.1).τ v.2.2).natDegree).bddAbove
  refine ⟨1 + (B₁ + B₂), fun p _ f η hη β => ?_⟩
  have aux_sym_5944 : (t.table f η).aux_decl_325 ⊆ t.aux_sym_69 c b f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have h_step_35614 := ht f η hη
  have hn := s.aux_lem_12650 η
  obtain ⟨Q, hQ, h_step_52439⟩ := trace_ring_hom_eq_zero_of_poly_lem ((submoduleDef_138 p (t.aux_sym_69 c b f)).polyCoeffDef_37 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (aux_decl_236 p)))
    (τ := fun γ => ((t.table f η).τ γ).map (aux_decl_236 p))
    (c₀ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (c₁ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (h_step_35614.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (h_step_35614.monic c).2)
    (fun c i hi => by
      rw [coeff_map, coe_mapRingHom]
      exact mem_of_poly_prime_lem_3 (hB₁ ⟨(f, η, c, ⟨i, hi.trans hn⟩), rfl⟩) (by push_cast; omega)
        fun e => aux_sym_5944 (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, i), rfl⟩⟩)))
    (fun γ => mem_of_poly_prime_lem_3 (hB₂ ⟨(f, η, γ), rfl⟩) (by push_cast; omega)
      fun e => aux_sym_5944 (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((submoduleDef_138 p (t.aux_sym_69 c b f)).polyCoeffDef_37 1).F ((1 + (B₁ + B₂)) * (∑ i, β i + 1) : ℕ) 0 :=
    ((submoduleDef_138 p (t.aux_sym_69 c b f)).polyCoeffDef_37 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, mem_of_prime_lem_60 hQ', fun x C => ?_⟩
  have aux_sym_398 : (Pi.evalRingHom (fun _ => aux_sym_1256.aux_sym_7932 p) x).comp (aux_decl_236 p) = x.aux_sym_269 :=
    RingHom.ext fun _ => rfl
  have hb' : (b.ringHomDef_94 x.aux_sym_269).AuxNs5487 := AuxNs1848.AuxNs5487.map (f := x.aux_sym_269) hb
  have hh := AuxNs1848.AuxNs5487.aux_lem_15905 (C := C) hb' (ht.map hb x.aux_sym_269 f η hη)
  refine h_step_52439 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, aux_sym_398]
    exact hh.eqn c'
  · rw [Polynomial.map_map, aux_sym_398]
    exact hh.trace γ

end aux_sym_5167.aux_sym_3096
