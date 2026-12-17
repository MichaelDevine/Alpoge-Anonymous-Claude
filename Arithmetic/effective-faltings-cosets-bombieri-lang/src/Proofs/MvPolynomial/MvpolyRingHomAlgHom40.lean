module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.MvPolynomial.MvpolyAlgHomAevalEq
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq26
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem12
public import Proofs.MvPolynomial.MvpolyPolyRingHom50

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3590

namespace AuxNs638

private theorem aux_lem_22119 {τ K : Type} [CommRing K] {e : ℕ} {x : K} (y : τ → K)
    (h : aux_sym_6190 e fun _ : Unit => x) : aux_sym_9536 e y x := by
  obtain ⟨p, hp, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) p, fun h0 => hp ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hz

private theorem aux_lem_6255 {τ Ω : Type} [Field Ω] [CharZero Ω] {y : τ → Ω}
    (hy : AlgebraicIndependent ℚ y) {e : ℕ} {x : Ω} (hx : aux_sym_9536 e y x) (halg : IsAlgebraic ℚ x)
        :
    aux_sym_6190 e fun _ : Unit => x := by
  obtain ⟨p, hp, hb, hz⟩ := AuxNs4389.aux_sym_7037.IntermediateFieldMvpolyNs6.mvpoly_aeval_ne_zero_lem_5 hy hx halg
  exact ⟨p, hp, hb, hz⟩

private theorem alg_hom_lem_2 (S : AuxNs1802) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E
    Ω] (e : S.E) :
    IsAlgebraic ℚ (algebraMap S.E Ω e) := by
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
theorem aux_lem_8560 {G G' : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (h_step_52494 : AuxNs2489
    G G')
    (aux_sym_3059 : AuxNs1276 G) (h_step_23698 : AuxNs4747 G) (S : AuxNs1802) {g : ℕ} {θ : S.k} (hA : S.AuxNs87 g θ)
        {n : ℕ}
    {u : S.G.AuxStruct13 S.E} {y : Fin (S.r + 1) → S.E} {b : Fin (S.r + 1)} (hn : n ≠ 0) (hng : n ≤ g)
        (h_step_13830 : n • u = 0)
    (huy : u.AuxNs346 y) (hyb : y b = 1) (l : Fin (S.r + 1)) : aux_sym_6190 (G' g) fun _ : Unit => y l :=
        by
  classical
  have hS := hA.1
  have hR : AuxNs32.aux_sym_309 G := hT.1.2.1
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_step_47391 : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hx : S.ω.auxDef_5983 b y := ⟨hA.2.1 b, hyb, fun i => huy.aeval_lem_2 S.homogeneous i⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_step_43070, hξ, -, hbasis, hsize, hspec, h_step_7366⟩ :=
    AuxNs5908.aux_lem_15065 hG h_step_52494 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k))
      (fun i => i.elim) hx (fun i => i.elim) le_rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hS' : S.AuxNs3915 m θ := hS.mono hgm
  have hy : AlgebraicIndependent ℚ fun t : T => ξ t := (S.aux_iff_lem_1309 _).1 hbasis.1
  have h_step_28868 : m ≤ G m := (hG.aux_sym_117 m).le
  obtain ⟨P, hP⟩ : ∃ P : S.G.AuxStruct13 Ω, P.AuxNs346 ξ :=
    AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous hξ.2.2 ⟨b, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have h_step_55692 : T.card ≤ m := (T.card_le_univ.trans (by simp)).trans (h_step_47391.trans hgm)
  obtain ⟨o₁, z, -, h_step_33366, hzs⟩ := aux_sym_3059 S m θ hS' Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (n : ℤ)) (by simpa using h_step_55692)
    hbasis.1 (fun _ => ⟨hP, by simp only [Int.natAbs_natCast]; omega, hsize⟩)
  rw [Fin.sum_univ_one, natCast_zsmul] at h_step_33366
  obtain ⟨o₂, c, hc, hc0, hcs⟩ := S.aux_exists_lem_463 hR hS' hy hP hP hsize hsize
  rw [sub_self] at hc0
  obtain ⟨e, he⟩ := alg_hom_eq_lem_78 S hc0 hc.2.1
  have : IsEmpty (∅ : Finset (Fin (S.r + 1))) := ⟨fun t => Finset.notMem_empty _ t.2⟩
  have h_step_39017 : S.AuxNs3565 (G m) (0 : S.G.AuxStruct13 Ω) o₂ c ∅ := by
    refine ⟨hc, hc0, algebraicIndependent_empty_type, fun l => aux_lem_22119 _ ?_⟩
    refine aux_lem_6255 hy (hcs l) ?_
    rw [← he l]
    exact alg_hom_lem_2 S (e l)
  have h_step_28278 : G (G m) ≤ G^[50] m := hG.aux_sym_3857 (i := 2) (by norm_num) le_rfl
  have hgen : AuxNs1889 (G (G m)) ξ T y := by
    refine of_mvpoly_finset_lem_15 hspec hbasis.1 fun H hH aux_sym_8036 => ?_
    have h := h_step_7366 (rename some H) ((hH.rename _).mono h_step_28278) (by rw [aeval_rename]; exact aux_sym_8036)
    rwa [aeval_rename] at h
  obtain ⟨q, hq, hq'⟩ := mvpoly_aeval_exists_lem_6 S hspec (a := X) (P := P) (p := u) (by simpa using hP)
    (by simpa using huy) n
  have hloc : n • u ∈ S.aux_sym_2671 (0 : S.G.AuxStruct13 Ω) := by rw [h_step_13830]; exact aux_mem_lem_1525 S
  have hcard : Fintype.card (Fin (S.r + 1)) ≤ G m := by simp only [Fintype.card_fin]; omega
  have h0 := h_step_23698 S (G m) Ω Ω (0 : S.G.AuxStruct13 Ω) o₂ c ∅ (by omega) h_step_39017 (Fin (S.r + 1)) ξ T y hcard
    hbasis.1
    hgen (n • P) (n • u) q z hq hq' h_step_33366 hzs hloc
  have h_step_38524 : n • P = 0 := aux_eq_zero_lem_2082 S h0
  have halg := aux_lem_7691 S hP hξ hn h_step_38524 l
  obtain ⟨t, ht⟩ : ∃ t, algebraMap S.E Ω t = ξ l :=
    RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one S.E (ξ l)
    (IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible halg.isIntegral)))
  have aux_sym_5826 : y l = t := by
    have h := hspec (X l - C t) (by rw [map_sub, aeval_X, aeval_C, ht, sub_self])
    rwa [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
  obtain ⟨p, hp, hpb, hpz⟩ :=
    aux_lem_6255 hy (hsize l) (by rw [← ht]; exact alg_hom_lem_2 S t)
  refine ⟨p, hp, hpb.mono ((hG.aux_sym_582 50 m).trans h_step_43070), ?_⟩
  rw [aux_sym_5826]
  apply (algebraMap S.E Ω).injective
  rw [map_zero, ← hpz, ← ht, ← aeval_algebraMap_apply]
  rfl

end AuxNs638

open AuxNs638 in
theorem aux_lem_29354 : AuxNs638 := by
  intro G G' G'' aux_sym_5952 hJ' hT h_step_52494 aux_sym_3059 h_step_23698 S g θ hA
  have hG' : aux_sym_8606 G' := hJ'.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨V, hVc, hV⟩ := finset_card_iff_lem_10 hG' (G' g) S.E
  have h3 : G'^[3] g ≤ G'' g := by
    have h1 : 3 ≤ G'^[99] g :=
      le_trans (by norm_num) ((hG'.aux_le_lem_4309 g).trans (hG'.aux_sym_3857 (by norm_num) le_rfl))
    exact (hG'.aux_le_lem_5661 h1).trans (by simpa using hJ'.2 g)
  have h1 : G' g ≤ G'' g := (hG'.aux_sym_3857 (i := 1) (by norm_num) le_rfl).trans h3
  refine ⟨V, ⟨hVc.trans h3, fun t ht => ((hV t).1 ht).mono h1⟩, ?_⟩
  intro n u y b hn hng h_step_13830 huy hyb l
  exact (hV _).2 (aux_lem_8560 aux_sym_5952.1 hT h_step_52494 aux_sym_3059 h_step_23698 S hA hn hng h_step_13830 huy hyb l)

end AuxNs3019.AuxNs3294
