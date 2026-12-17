module
public import Proofs.IntermediateField.IntermediateFieldPolyRingHom10
public import Proofs.Polynomial.PolyPrimeMem

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module aux_sym_5167.aux_sym_3096.AuxNs2295
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {A : Type} [CommRing A] {b : AuxNs1848 s A} {P : AuxNs484 A} {c c' : s.σ.Γ} {e : ℕ}

private def auxDef_811 (Q : A[X][Y]) : ℕ := Q.natDegree + Q.support.sup fun j => (Q.coeff j).natDegree

private theorem poly_le_lem_35 (Q : A[X][Y]) : Q.natDegree ≤ auxDef_811 Q := Nat.le_add_right _ _

private theorem poly_coeff_le_lem_57 (Q : A[X][Y]) (j : ℕ) : (Q.coeff j).natDegree ≤ auxDef_811 Q := by
  by_cases hj : j ∈ Q.support
  · exact (Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hj).trans (Nat.le_add_left _ _)
  · rw [Polynomial.notMem_support_iff.1 hj, natDegree_zero]
    exact Nat.zero_le _

private theorem of_poly_ring_hom_lem_20 {T : Type} [CommRing T] {Φ : AuxNs6441 T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {Q : A[X][Y]} (hQ : polyCoeffDef_23 Q ⊆ Z) (hd : auxDef_811 Q ≤ d) :
    Φ.AuxNs2282 d (Q.map (mapRingHom f)) := by
  refine ⟨natDegree_map_le.trans ((poly_le_lem_35 Q).trans hd), fun j => ⟨?_, fun i => ?_⟩⟩
  · rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans ((poly_coeff_le_lem_57 Q j).trans hd)
  · rw [coeff_map, coe_mapRingHom, coeff_map]
    exact hf _ (hQ ⟨(i, j), rfl⟩)

private theorem of_poly_ring_hom_lem_4 {T : Type} [CommRing T] {Φ : AuxNs6441 T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {q : A[X]} (hq : coeffDef_19 q ⊆ Z) (hd : q.natDegree ≤ d) :
    Φ.AuxNs2282 d (C (q.map f)) :=
  AuxNs6441.of_poly_coeff_lem_24 (natDegree_map_le.trans hd) fun i => by
    rw [coeff_map]
    exact hf _ (hq ⟨i, rfl⟩)

theorem AuxNs484.AuxNs5487.aux_sym_3218 (h : P.AuxNs5487 b c c' e) (he : 0 < e) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : auxDef_13761 s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ submoduleDef_114 p (P.aux_sym_69 b c e) (k * p), ∀ (x : AuxNs2342 p A) (C : AuxNs4184 b x),
        C.auxDef_4657 i j m = r x := by
  classical
  set N : auxDef_13761 s.σ.g → A[X][Y] := fun i => b.aux_sym_1845 c (s.basis i) %ₘ b.aux_sym_4716 c with hN
  set d : ℕ := 1 + auxDef_811 (b.aux_sym_4716 c) + auxDef_811 P.num + auxDef_811 P.den + auxDef_811 P.fld_2484 +
    auxDef_811 P.fld_918 + P.n.natDegree + (P.polyCoeffDef_32 ^ e).natDegree + P.a.natDegree +
      ∑ i, auxDef_811 (N i) with hd
  have h_step_3918 : ∀ i, auxDef_811 (N i) ≤ d := fun i => by
    have := Finset.single_le_sum (f := fun i => auxDef_811 (N i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have aux_sym_1538 : 1 ≤ d := by omega
  clear_value d
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, fun p _ i j m hm => ?_⟩
  set Z := P.aux_sym_69 b c e with h_step_28647
  by_cases aux_sym_8036 : IsEmpty (AuxNs2342 p A)
  · exact ⟨0, zero_mem _, fun x => aux_sym_8036.elim x⟩
  have : Nonempty (AuxNs2342 p A) := not_isEmpty_iff.1 aux_sym_8036
  obtain ⟨g, hg0, hg1, hgt⟩ := ring_hom_eq_of_prime_lem_3 p A
  set Φ := submoduleDef_138 p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, polyCoeffDef_23 Q ⊆ polyCoeffDef_23 (b.aux_sym_4716 c) ∪ polyCoeffDef_23 P.num ∪ polyCoeffDef_23 P.den ∪
      polyCoeffDef_23 P.fld_2484 ∪ polyCoeffDef_23 P.fld_918 ∪ coeffDef_19 P.n ∪ coeffDef_19 P.a ∪
        coeffDef_19 (P.polyCoeffDef_32 ^ e) ∪ ⋃ i, polyCoeffDef_23 (b.aux_sym_1845 c (s.basis i) %ₘ b.aux_sym_4716 c) → polyCoeffDef_23 Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have aux_sym_1266 : ∀ {q : A[X]}, coeffDef_19 q ⊆ polyCoeffDef_23 (b.aux_sym_4716 c) ∪ polyCoeffDef_23 P.num ∪ polyCoeffDef_23 P.den ∪
      polyCoeffDef_23 P.fld_2484 ∪ polyCoeffDef_23 P.fld_918 ∪ coeffDef_19 P.n ∪ coeffDef_19 P.a ∪
        coeffDef_19 (P.polyCoeffDef_32 ^ e) ∪ ⋃ i, polyCoeffDef_23 (b.aux_sym_1845 c (s.basis i) %ₘ b.aux_sym_4716 c) → coeffDef_19 q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have h_step_1054 : ∀ a ∈ Z, aux_decl_236 p a ∈ Φ.F d 0 := fun a ha => by
    rw [hΦ, aux_iff_lem_211]
    exact aux_lem_8859 subset_rfl (by omega) (aux_mem_lem_2674 ha)
  have hZc : ∀ a ∈ Z, (wittRingHomCoeffDef.comp g) a ∈ Φ.F d 0 := fun a ha => by
    rw [RingHom.comp_apply, hg0]
    exact h_step_1054 a ha
  have h_step_10824 : ∀ a ∈ Z, g a ∈ (Φ.aux_decl_826 p).F d 0 := fun a ha => by
    refine AuxNs6441.aux_iff_lem_1776.2 ⟨by rw [hg0]; exact h_step_1054 a ha, ?_⟩
    rw [hg1, show ((p : ℤ) * d) = ((p * d : ℕ) : ℤ) by push_cast; ring, hΦ, aux_iff_lem_211]
    exact aux_lem_8859 subset_rfl (by nlinarith) (aux_mem_lem_266 ha)
  set D := P.ringHomDef_7 b c e g with h_step_7547
  have hG : D.G.Monic := (AuxNs38.poly_lem_7 b.core c).map _
  have hm' : D.m.Monic := (h.aux_sym_9797.aux_decl_332.pow e).map _
  have hD : D.AuxNs2282 Φ d := by
    refine ⟨of_poly_ring_hom_lem_20 h_step_10824 (hZ2 ?_) (by omega), of_poly_ring_hom_lem_20 h_step_10824 (hZ2 ?_) (by omega),
      of_poly_ring_hom_lem_20 h_step_10824 (hZ2 ?_) (by omega), of_poly_ring_hom_lem_4 hZc (aux_sym_1266 ?_) (by omega),
      of_poly_ring_hom_lem_4 hZc (aux_sym_1266 ?_) (by omega), of_poly_ring_hom_lem_4 hZc (aux_sym_1266 ?_) (by omega),
      of_poly_ring_hom_lem_20 hZc (hZ2 ?_) (by omega)⟩ <;> intro a ha <;> simp only [Set.mem_union] <;> tauto
  have h_step_16038 : ∀ i, Φ.AuxNs2282 d ((N i).map (mapRingHom (aux_decl_236 p))) := fun i =>
    of_poly_ring_hom_lem_20 h_step_1054 (hZ2 fun a ha => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩)) (h_step_3918 i)
  have hPb : Φ.AuxNs2282 d (P.fld_2484.map (mapRingHom (aux_decl_236 p))) :=
    of_poly_ring_hom_lem_20 h_step_1054 (hZ2 fun a ha => by simp only [Set.mem_union]; tauto) (by omega)
  set B := (P.polyDef_16 b c i j m (p + 1)).map (mapRingHom (aux_decl_236 p)) with h_step_18648
  have hB : B ∈ (Φ.aux_sym_3472 d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.aux_sym_3472 d).mul_mem ((Φ.aux_sym_3472 d).mul_mem ((Φ.aux_sym_3472 d).aux_lem_26 (h_step_16038 i).mem_of_poly_lem_30 m)
      (h_step_16038 j).mem_of_poly_lem_30) ((Φ.aux_sym_3472 d).aux_lem_26 hPb.mem_of_poly_lem_30 (p + 1))
    rw [h_step_18648, AuxNs484.polyDef_16, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.aux_sym_3472 d).aux_mem_lem_26 h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := AuxNs580.aux_sym_1144 hD hG hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have h_step_28542 : 4 ≤ i.1.1 := (Finset.mem_Icc.1 i.1.2).1
  have h_step_53195 : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m h_step_28542).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.aux_sym_42 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.aux_mem_lem_26 hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, aux_iff_lem_211] at hr'
  refine ⟨D.aux_sym_42 B (p + 1), aux_lem_8859 subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.aux_eq_lem_10362 he C hm]
  set ev := Pi.evalRingHom (fun _ : AuxNs2342 p A => aux_sym_1256.aux_sym_7932 p) x with aux_sym_398
  have hz : ev.comp (wittRingHomCoeffDef.comp g) = wittRingHomCoeffDef.comp x.auxDef_48 := by
    rw [x.aux_eq_lem_15469]
    refine RingHom.ext fun a => ?_
    simp [aux_sym_398, hg0, AuxNs2342.aux_sym_269, WittVector.constantCoeff_apply]
  have hgx : (aux_decl_402 ev).comp g = x.auxDef_48 := hgt x
  have h_step_14152 : D.aux_decl_402 ev = P.ringHomDef_7 b c e x.auxDef_48 := by
    simp only [h_step_7547, AuxNs580.aux_decl_402, AuxNs484.ringHomDef_7, ringHomDef_71, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have h_step_24503 : B.map (mapRingHom ev) = (P.polyDef_16 b c i j m (p + 1)).map (mapRingHom x.aux_sym_269) := by
    rw [h_step_18648, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.aux_sym_42 B (p + 1))
  rw [AuxNs580.eq_of_ring_hom_lem_333 D hG hm' ev B (p + 1), h_step_14152, h_step_24503]

end aux_sym_5167.aux_sym_3096
