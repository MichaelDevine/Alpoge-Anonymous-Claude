module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem5
public import Proofs.MvPolynomial.MvpolyPolyIdeal11
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly32
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly62
public import Proofs.MvPolynomial.MvpolyMatrixRingHomEq
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : aux_sym_9536 a y x)
    (hab : a ≤ b) : aux_sym_9536 b y x :=
  h.imp fun _ hH => ⟨hH.1, (aux_lem_31905 _ Unit a b _ 0).1 hab hH.2.1, hH.2.2⟩

private theorem aux_sym_6756 {E : AuxNs1828} {a b : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : E.AuxStruct302 a w) (hab : a ≤ b) :
    E.AuxStruct302 b w :=
  ⟨h.1.trans hab, h.2.1.trans hab, fun l => aux_sym_10705 (h.2.2 l) hab⟩

private theorem of_mvpoly_poly_lem_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs4315 a q)
    (hab : a ≤ b) : AuxNs4315 b q :=
  ⟨h.1.trans hab, fun k => (aux_lem_31905 _ Unit a b _ 0).1 hab (h.2 k)⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : aux_sym_9536 b y 0 := by
  refine ⟨X none, X_ne_zero _, (aux_lem_31905 _ Unit 1 b _ 0).1 hb ((aux_lem_31905 _ Unit 1 1 0 0).2.2.1 none), ?_⟩
  simp

private theorem aux_lem_6301 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_32240 : AuxNs32.AuxNs2804 G) (E : AuxNs1828) {b n : ℕ} {x : E.K}
    (hx : aux_sym_9536 b E.y x) (hn : n ≤ b) : aux_sym_9536 (G^[2] b) E.y ((n : E.K) * x) := by
  have hn' : aux_sym_9536 (G b) E.y ((n : ℤ) : E.K) :=
    (h_step_32240 E b x x hx hx).2.2.2.2.2 n (by simpa using hn.trans Nat.lt_two_pow_self.le)
  rw [Int.cast_natCast] at hn'
  exact (h_step_32240 E (G b) _ _ hn' (aux_sym_10705 hx (hG.aux_sym_117 b).le)).2.1

private theorem mvpoly_poly_eq_zero_lem_21 {x : aux_sym_10545 g} {b c k : ℕ} (aux_sym_6142 : 0 < k) (hk : k ^ b ≤ 2 ^ c)
    {q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ)} (hqm : q.Monic) (hqb : AuxNs4315 b q)
    (hq : q.eval₂ (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M)) x = 0) :
    ∃ q' : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q'.Monic ∧ AuxNs4315 (b + c) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M)) ((k : aux_sym_10545 g) * x) = 0 := by
  refine ⟨q.scaleRoots (k : MvPolynomial (aux_sym_10374 g M) ℤ), (Polynomial.monic_scaleRoots_iff _).mpr hqm,
    ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_scaleRoots]
    exact hqb.1.trans (Nat.le_add_right _ _)
  · rw [Polynomial.coeff_scaleRoots, ← map_natCast (C : ℤ →+* MvPolynomial (aux_sym_10374 g M) ℤ), ← map_pow]
    refine (aux_lem_31905 _ Unit b c _ _).2.2.2.2.2.2.1 (hqb.2 i) ((aux_lem_31905 _ Unit c c 0 0).2.2.2.1 _ ?_)
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.pow_le_pow_right aux_sym_6142 ((Nat.sub_le _ _).trans hqb.1)).trans hk
  · simpa using Polynomial.scaleRoots_eval₂_eq_zero (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M))
      (s := (k : MvPolynomial (aux_sym_10374 g M) ℤ)) hq

private theorem finset_sum_lt_lem_11 {α : Type} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∑ d ∈ Finset.range a, (if d < b then f d else 0) = ∑ d ∈ Finset.range (min a b), f d := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [lt_min_iff]

private theorem aux_lem_33265 {L : Type} [Field L] [Algebra ℚ L] {R S : Subalgebra ℚ L}
    (h : ∀ a ∈ S, IsIntegral R a) {x : L} (hx : IsIntegral S x) : IsIntegral R x := by
  let f : S →+* integralClosure R L := (algebraMap S L).codRestrict (integralClosure R L) fun a => h a a.2
  obtain ⟨p, aux_sym_6094, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f, aux_sym_6094.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem of_subalgebra_lem_53 {L : Type} [Field L] [Algebra ℚ L] {R : Subalgebra ℚ L} {x : L} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

private theorem mem_of_subalgebra_lem_23 {S : Subalgebra ℚ (aux_sym_10545 g)} {x : aux_sym_10545 g} {n : ℕ}
    (hn : 0 < n) (h : (n : aux_sym_10545 g) * x ∈ S) : x ∈ S := by
  have hn' : (n : aux_sym_10545 g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (aux_sym_10545 g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem aux_le_lem_8559 :
    Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M)) ≤ subalgebraDef_12 g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨aux_sym_3115 M a, aux_sym_4061 M a, rfl⟩)

private theorem alg_hom_mem_lem_47 {r : aux_sym_765 g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))) :
    algebraMap (aux_sym_765 g) (aux_sym_10545 g) r ∈ Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem mem_of_submodule_alg_hom_lem_7 {s : Finset (aux_sym_765 g)}
    (hs : (aux_sym_7552 g M : Set (aux_sym_765 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))) (s : Set (aux_sym_765 g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))) (aux_sym_10545 g))
    (hN : ∀ F ∈ s, algebraMap (aux_sym_765 g) (aux_sym_10545 g) F ∈ N) {y : aux_sym_10545 g}
    (hy : y ∈ subalgebraDef_12 g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, alg_hom_mem_lem_47 a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem aux_lem_5893 (hfin : submoduleFinsetDef_6 g M) {x : aux_sym_10545 g}
    (hx : x ∈ subalgebraDef_12 g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set h_step_26274 := Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g)
  set N : Submodule h_step_26274 (aux_sym_10545 g) := Submodule.span h_step_26274 (f '' (s : Set (aux_sym_765 g)))
  have hsub₁ : ∀ y ∈ subalgebraDef_12 g M, y ∈ N := fun y hy =>
    mem_of_submodule_alg_hom_lem_7 hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have h_step_46885 : ∀ y ∈ N, y ∈ subalgebraDef_12 g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (aux_le_lem_8559 a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (h_step_46885 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem mem_of_option_lem_2 (o : Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) :
    algHomComplexOptionDef g M o ∈ subalgebraDef_12 g M := by
  rcases o with _ | a | f | E
  · exact Subalgebra.mem_map.mpr ⟨_, alg_hom_complex_mem_lem_3 M, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, aux_sym_4061 M a, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, aux_mem_lem_1733 M f, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, aux_mem_lem_2077 M E, rfl⟩

private theorem aeval_eval_of_mvpoly_lem_18 (P : AuxNs3551 g M) (q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ))
    (y : P.η) : aeval P.auxDef_10981 (q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.AuxNs73 ℤ)) =
      q.eval₂ (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M)) (P.gen y) := by
  have hφ : ((aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g) : MvPolynomial P.AuxNs73 ℤ →+* aux_sym_10545 g).comp
      (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun a => by simp [AuxNs3551.auxDef_10981])
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, hφ, AlgHom.coe_toRingHom, aeval_X]
  rfl

theorem aux_lem_27 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) (hF : subfieldDef_6) (h_step_52168 : auxDef_2144 g M)
    {s : ℕ} (hs : g + M ≤ s) (hw : auxDef_11311 s (aux_sym_10183 g M)) : ∃ P : AuxNs3551 g M, AuxNs2734 P (G^[12] s) := by
  classical
  obtain ⟨τ, hτ, y, hy, h_step_19443, h_step_19653, hsize⟩ := hw
  let E : AuxNs1828 := AuxNs1828.mk (auxDef_9557 g) τ y hy
  let ψ : aux_sym_10545 g →+* E.K := localizationRingHomDef_4 g
  have h_step_32261 : ∀ o, aux_sym_9536 s E.y (ψ (algHomComplexOptionDef g M o)) := fun o => by
    rw [show ψ (algHomComplexOptionDef g M o) = aux_sym_10183 g M (.inl o) from eq_of_option_lem_68 o]
    exact hsize _
  have h_step_32240 : AuxNs32.AuxNs2804 G := hT.1.1.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.aux_sym_3857 h le_rfl
  have hsG : ∀ i, s ≤ G^[i] s := fun i => hG.aux_sym_582 i s
  have hfin : submoduleFinsetDef_6 g M := h_step_52168.2.2.2.1
  have h_step_54586 : card (Option (aux_sym_10374 g M ⊕ Frame g M ⊕ (Fin g → aux_sym_10374 g M))) ≤ s :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans h_step_19653
  have h_step_48925 : card (aux_sym_10374 g M) ≤ s :=
    (Fintype.card_le_of_injective (fun a => (some (Sum.inl a) : Option (aux_sym_10374 g M ⊕ Frame g M ⊕
      (Fin g → aux_sym_10374 g M)))) fun a b h => by simpa using h).trans h_step_54586
  have h_step_17849 : card (Frame g M ⊕ (Fin g → aux_sym_10374 g M)) ≤ s :=
    (Fintype.card_le_of_injective (fun o => (some (Sum.inr o) : Option (aux_sym_10374 g M ⊕ Frame g M ⊕
      (Fin g → aux_sym_10374 g M)))) fun a b h => by simpa using h).trans h_step_54586
  have hw0 : E.AuxStruct302 s fun o => ψ (algHomComplexOptionDef g M o) := ⟨h_step_19443, h_step_54586, h_step_32261⟩
  have hθ : ∀ b, s ≤ b → E.AuxStruct302 b fun a => ψ (algHomDef_40 M a) := fun b hb =>
    aux_sym_6756 ⟨h_step_19443, h_step_48925, fun a => h_step_32261 (some (.inl a))⟩ hb
  have h_step_37002 : Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M)) ≤ subalgebraDef_3 g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact Algebra.subset_adjoin ⟨some (.inl a), rfl⟩)
  have h_step_34383 : subalgebraDef_3 g M ≤ subalgebraDef_12 g M :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr mem_of_option_lem_2)
  have h_step_16781 : ∀ x, IsIntegral (subalgebraDef_3 g M) x →
      IsIntegral (Algebra.adjoin ℚ (Set.range (algHomDef_40 (g := g) M))) x := fun x hx =>
    aux_lem_33265 (fun a ha => aux_lem_5893 hfin (h_step_34383 ha)) hx
  obtain ⟨z, h_step_22213, h_step_29615, h_step_26873⟩ := submodule_mem_of_ring_hom_lem_3 hT.2.2.2.2.2.2.2 E ψ hw0
  choose D xs hxs hsum using fun i => finset_sum_eq_lem_39 (h_step_29615 i).1 (h_step_29615 i).2
  have h_step_35424 := fun i => eq_zero_of_ring_hom_finset_lem hT.1 hG E ψ (hs.trans (hG.aux_sym_117 s).le) (aux_sym_6756 hw0 (hG.aux_sym_117 s).le)
    (h_step_29615 i).1 (h_step_22213.2.2 i) (fun d => ⟨(hxs i d).1, (hxs i d).2.1⟩) (hsum i)
  let K := G^[4] (G s)
  have h_step_29430 : ∀ i, ∀ d < D i, K ≤ d → xs i d = 0 := fun i => (h_step_35424 i).1
  have h_step_17750 : ∀ i, ∀ d < D i, aux_sym_9536 K E.y (ψ (xs i d)) := fun i => (h_step_35424 i).2
  have hK : K ≤ G^[5] s := le_rfl
  have hsK : s ≤ K := hsG 5
  let fr : Fin (G s) → Fin K → aux_sym_10545 g := fun i d => if (d : ℕ) < D i then xs i d else 0
  have h_step_24158 : ∀ i (d : Fin K), AuxNs4854 d (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    · exact (hxs i d).1
    · simpa using (hxs i d).1.aux_lem_101 0
  have h_step_47113 : ∀ i d, fr i d ∈ subfieldDef_14 g M := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.1, zero_mem _]
  have h_step_42287 : ∀ i d, IsIntegral (subalgebraDef_3 g M) (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.2, isIntegral_zero]
  have h_step_47184 : ∀ i d, aux_sym_9536 K E.y (ψ (fr i d)) := fun i d => by
    simp only [fr]
    split_ifs with h
    · exact h_step_17750 i d h
    · rw [map_zero]
      exact aux_lem_19447 _ (le_trans (by omega : 1 ≤ s + 2) ((hG.aux_le_lem_2123 s).trans (hG.aux_sym_582 4 (G s))))
  have h_step_44917 : ∀ i, z i = ∑ d : Fin K, fr i d := fun i => by
    have h1 : ∑ d : Fin K, fr i d = ∑ d ∈ Finset.range K, (if d < D i then xs i d else 0) :=
      Fin.sum_univ_eq_sum_range (fun d => if d < D i then xs i d else 0) K
    rw [h1, finset_sum_lt_lem_11, min_comm, ← finset_sum_lt_lem_11, hsum i]
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs with h
    · rfl
    · exact h_step_29430 i d (Finset.mem_range.mp hd) (not_lt.mp h)
  choose m hm0 h_step_30578 q hqm hqb h_step_38878 using fun i d =>
    mvpoly_poly_eq_zero_of_ring_hom_lem_2 hT.1 hG E ψ (hθ K hsK) (h_step_47184 i d) (h_step_16781 _ (h_step_42287 i d))
  let h_step_55704 : Frame g M ⊕ (Fin g → aux_sym_10374 g M) → aux_sym_10545 g := fun o => algHomComplexOptionDef g M (some (.inr o))
  choose h_step_46425 h_step_33108 h_step_17624 h_step_18979 h_step_50556 h_step_29294 h_step_22937 using fun o =>
    mvpoly_poly_eq_zero_of_ring_hom_lem_2 hT.1 hG E ψ (hθ s le_rfl) (h_step_32261 (some (.inr o)))
      (aux_lem_5893 hfin (mem_of_option_lem_2 (some (.inr o))))
  let n := ∏ o, h_step_46425 o
  have aux_sym_1930 : 0 < n := Finset.prod_pos fun o _ => h_step_33108 o
  have hnle : n ≤ G^[4] s :=
    (Finset.prod_le_pow_card _ _ _ fun o _ => h_step_17624 o).trans
      ((Nat.pow_le_pow_right ((hG.aux_sym_117 _).trans_le' (Nat.zero_le _)) (by rw [Finset.card_univ]; exact h_step_17849)).trans
        (hG.aux_sym_32 (i := 3) (b := s) le_rfl (hsG 3)))
  have h_step_5033 : ∀ o, ∃ q' : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q'.Monic ∧
      AuxNs4315 (G^[12] s) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M)) ((n : aux_sym_10545 g) * h_step_55704 o) = 0 := by
    intro o
    obtain ⟨k, hk⟩ : h_step_46425 o ∣ n := Finset.dvd_prod_of_mem h_step_46425 (Finset.mem_univ o)
    have aux_sym_6142 : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
    have hkle : k ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_left k (h_step_33108 o)
    have h_step_35319 : k ^ G^[3] s ≤ 2 ^ G^[5] s :=
      (Nat.pow_le_pow_left (hkle.trans hnle) _).trans ((Nat.pow_le_pow_right (by omega) (hle (by norm_num))).trans
        ((hG.aux_sym_32 le_rfl le_rfl).trans Nat.lt_two_pow_self.le))
    obtain ⟨q', h1, h2, h3⟩ := mvpoly_poly_eq_zero_lem_21 aux_sym_6142 h_step_35319 (h_step_50556 o) (h_step_29294 o) (h_step_22937 o)
    refine ⟨q', h1, of_mvpoly_poly_lem_7 h2 ((hG.aux_sym_266 (hle (by norm_num)) le_rfl).trans (hle (by norm_num))), ?_⟩
    rw [show (n : aux_sym_10545 g) * h_step_55704 o = (k : aux_sym_10545 g) * ((h_step_46425 o : aux_sym_10545 g) * h_step_55704 o) by
      rw [hk]; push_cast; ring]
    exact h3
  have aux_sym_5102 : algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M) = algHomComplexOptionDef g M none :=
    IsScalarTower.algebraMap_apply ℂ (aux_sym_765 g) (aux_sym_10545 g) _
  let gen : Unit ⊕ ((Frame g M ⊕ (Fin g → aux_sym_10374 g M)) ⊕ (Fin (G s) × Fin K)) → aux_sym_10545 g :=
    Sum.elim (fun _ => algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M))
      (Sum.elim (fun o => (n : aux_sym_10545 g) * h_step_55704 o) fun p => (m p.1 p.2 : aux_sym_10545 g) * fr p.1 p.2)
  let wt : Unit ⊕ ((Frame g M ⊕ (Fin g → aux_sym_10374 g M)) ⊕ (Fin (G s) × Fin K)) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => auxDef_4242 g) fun _ => g + 2) fun p => (p.2 : ℕ))
  have h_step_9846 : ∀ l, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧ AuxNs4315 (G^[12] s) q ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M)) (gen l) = 0 := by
    rintro (_ | o | ⟨i, d⟩)
    · have hM : 0 < M := h_step_52168.2.1
      have hN : 8 * M ^ 2 ≠ 0 := by positivity
      refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN, ⟨?_, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.natDegree_X_pow_sub_C]
        have hMs : M ≤ G^[1] s := (by omega : M ≤ s).trans (hsG 1)
        have h_step_21241 : 8 ≤ G^[2] s := (by norm_num : 8 ≤ 1000).trans (hG.aux_le_lem_4309 s)
        have h_step_24407 : M * M ≤ G^[2] s := hG.aux_sym_351 hMs hMs
        rw [sq]
        exact (hG.aux_sym_351 h_step_21241 h_step_24407).trans (hle (by norm_num))
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        have hC : ∀ c : ℤ, c.natAbs ≤ 1 → aux_sym_388 (G^[12] s) (C c : MvPolynomial (aux_sym_10374 g M) ℤ) :=
          fun c hc => (aux_lem_31905 _ Unit (G^[12] s) 0 0 0).2.2.2.1 c (hc.trans Nat.one_le_two_pow)
        split_ifs
        · simpa using hC 0 (by norm_num)
        · simpa using hC 1 (by norm_num)
        · simpa using hC (-1) (by norm_num)
        · simpa using hC 0 (by norm_num)
      · have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN).pow_eq_one
        push_cast at h
        simp [gen, auxDef_11426, ← map_pow, h]
    · exact h_step_5033 o
    · exact ⟨q i d, hqm i d, of_mvpoly_poly_lem_7 (hqb i d)
        ((hG.aux_le_lem_9759 3 hK).trans (hle (by norm_num))), h_step_38878 i d⟩
  have h_step_14750 : ∀ l, AuxNs4854 (wt l) (gen l) := by
    rintro (_ | (f | E') | ⟨i, d⟩)
    · change AuxNs4854 0 (algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M))
      rw [IsScalarTower.algebraMap_apply ℂ (aux_sym_765 g) (aux_sym_10545 g)]
      exact alg_hom_lem_9 (alg_hom_complex_lem_23 _)
    · have h := (alg_hom_lem_9 (aux_lem_22358 M f)).aux_lem_101 (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (alg_hom_lem_9 (aux_lem_27246 M E')).aux_lem_101 (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (h_step_24158 i d).aux_lem_101 (m i d : ℤ)
      rw [Int.cast_natCast] at h
      exact h
  have h_step_2526 : ∀ l, gen l ∈ subfieldDef_14 g M := by
    rintro (_ | o | ⟨i, d⟩)
    · change algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M) ∈ _
      rw [aux_sym_5102]
      exact Subfield.subset_closure ⟨none, rfl⟩
    · exact mul_mem (natCast_mem _ n) (Subfield.subset_closure ⟨some (.inr o), rfl⟩)
    · exact mul_mem (natCast_mem _ _) (h_step_47113 i d)
  have h_step_32260 : ∀ x ∈ subfieldDef_14 g M, x ∈ subfieldDef_2 g M := fun x hx =>
    (Subfield.closure_le.mpr (Set.range_subset_iff.mpr fun o =>
      aux_subset_lem_195 g M (mem_of_option_lem_2 o))) hx
  set A := Algebra.adjoin ℚ (Set.range (Sum.elim (algHomDef_40 M) gen))
  have h_step_8072 : ∀ o, algHomComplexOptionDef g M o ∈ A := by
    rintro (_ | a | o)
    · rw [← aux_sym_5102]
      exact Algebra.subset_adjoin ⟨.inr (.inl ()), rfl⟩
    · exact Algebra.subset_adjoin ⟨.inl a, rfl⟩
    · exact mem_of_subalgebra_lem_23 aux_sym_1930 (Algebra.subset_adjoin ⟨.inr (.inr (.inl o)), rfl⟩)
  have hRA : subalgebraDef_3 g M ≤ A := Algebra.adjoin_le (Set.range_subset_iff.mpr h_step_8072)
  have h_step_19002 : ∀ i, z i ∈ A := fun i => by
    rw [h_step_44917 i]
    exact Subalgebra.sum_mem _ fun d _ =>
      mem_of_subalgebra_lem_23 (hm0 i d) (Algebra.subset_adjoin ⟨.inr (.inr (.inr (i, d))), rfl⟩)
  have h_step_9633 : ∀ x ∈ subfieldDef_14 g M, IsIntegral (subalgebraDef_3 g M) x → x ∈ A := by
    intro x hx hi
    have h := h_step_26873 x hx hi
    clear hx hi
    induction h using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      exact h_step_19002 i
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul a _ _ h =>
      rw [Subalgebra.smul_def]
      exact mul_mem (hRA a.2) h
  have h_step_10760 : subalgebraDef_12 g M ≤ A := by
    intro x hx
    have h := hF g M h_step_52168 x (aux_subset_lem_195 g M hx)
    have hr : (Set.range fun o => aux_sym_10183 g M (.inl o)) = (localizationRingHomDef_4 g) '' Set.range (algHomComplexOptionDef g M) := by
      ext t
      constructor
      · rintro ⟨o, rfl⟩
        exact ⟨_, ⟨o, rfl⟩, eq_of_option_lem_68 o⟩
      · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
        exact ⟨o, (eq_of_option_lem_68 o).symm⟩
    rw [hr, ← RingHom.map_field_closure] at h
    obtain ⟨x', hx', hxx⟩ := Subfield.mem_map.mp h
    rw [(localizationRingHomDef_4 g).injective hxx] at hx'
    exact h_step_9633 x hx' (aux_lem_33265 (fun a ha => of_subalgebra_lem_53 (h_step_37002 ha))
      (aux_lem_5893 hfin hx))
  have h_step_17514 : ∀ l, IsIntegral (subalgebraDef_3 g M) (gen l) := by
    rintro (_ | o | ⟨i, d⟩)
    · change IsIntegral _ (algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M))
      rw [aux_sym_5102]
      exact of_subalgebra_lem_53 (Algebra.subset_adjoin ⟨none, rfl⟩)
    · exact of_subalgebra_lem_53 (mul_mem (natCast_mem _ n) (Algebra.subset_adjoin ⟨some (.inr o), rfl⟩))
    · exact (of_subalgebra_lem_53 (natCast_mem _ _)).mul (h_step_42287 i d)
  have hAF : ∀ a ∈ A, a ∈ subfieldDef_14 g M := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [Subfield.subset_closure ⟨some (.inl a), rfl⟩, h_step_2526 l]
    | algebraMap r =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  have hAI : ∀ a ∈ A, IsIntegral (subalgebraDef_3 g M) a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [of_subalgebra_lem_53 (Algebra.subset_adjoin ⟨some (.inl a), rfl⟩), h_step_17514 l]
    | algebraMap r => exact of_subalgebra_lem_53 (Subalgebra.algebraMap_mem _ r)
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  have hnormal : IsIntegrallyClosed A := by
    rw [isIntegrallyClosed_iff (FractionRing A)]
    intro x hx
    let phi : FractionRing A →+* aux_sym_10545 g :=
      IsFractionRing.lift (g := algebraMap A (aux_sym_10545 g)) Subtype.val_injective
    have hφ : ∀ a : A, phi (algebraMap A (FractionRing A) a) = a := fun a => IsFractionRing.lift_algebraMap _ _
    have hcomp : phi.comp (algebraMap A (FractionRing A)) = algebraMap A (aux_sym_10545 g) := RingHom.ext hφ
    have hxA : IsIntegral A (phi x) := by
      obtain ⟨p, aux_sym_6094, hp⟩ := hx
      refine ⟨p, aux_sym_6094, ?_⟩
      have h := congrArg phi hp
      rwa [Polynomial.hom_eval₂, hcomp, map_zero] at h
    have hxF : phi x ∈ subfieldDef_14 g M := by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [map_div₀, hφ, hφ]
      exact div_mem (hAF _ a.2) (hAF _ b.2)
    refine ⟨⟨phi x, h_step_9633 _ hxF (aux_lem_33265 hAI hxA)⟩, phi.injective ?_⟩
    rw [hφ]
  refine ⟨{
    η := Unit ⊕ ((Frame g M ⊕ (Fin g → aux_sym_10374 g M)) ⊕ (Fin (G s) × Fin K))
    h_step_18541 := inferInstance
    h_step_53960 := inferInstance
    wt := wt
    gen := gen
    root := .inl ()
    aux_sym_1871 := rfl
    fld_2542 := rfl
    fld_2574 := h_step_14750
    fld_2579 := fun l => h_step_32260 _ (h_step_2526 l)
    integral := fun l => (h_step_9846 l).imp fun _ h => ⟨h.1, h.2.2⟩
    fld_1130 := h_step_10760
    normal := hnormal }, ?_⟩
  refine ⟨hs.trans (hsG 12), ⟨τ, hτ, y, hy, h_step_19443.trans (hsG 12), ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    have hX : 1000 ≤ G^[6] s := (hG.aux_le_lem_4309 s).trans (hle (by norm_num))
    have hGK : G s * K ≤ G^[6] s := hG.aux_sym_351 (i := 5) (hle (i := 1) (j := 5) (by norm_num)) hK
    have h5 : s ≤ G^[6] s := hsG 6
    have h_step_26865 : G^[6] s * G^[6] s ≤ G^[12] s := (hG.aux_sym_351 le_rfl le_rfl).trans (hle (by norm_num))
    have h_step_11137 : 5 * G^[6] s ≤ G^[6] s * G^[6] s := Nat.mul_le_mul_right _ (by omega)
    simp only [AuxNs3551.AuxNs73, card_sum, card_prod, card_fin, card_unit] at h_step_17849 h_step_48925 h_step_19653 ⊢
    linarith
  · rintro ((a | (_ | o | ⟨i, d⟩)) | l)
    · exact aux_sym_10705 (h_step_32261 (some (.inl a))) (hsG 12)
    · change aux_sym_9536 _ E.y (ψ (algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M)))
      rw [aux_sym_5102]
      exact aux_sym_10705 (h_step_32261 none) (hsG 12)
    · change aux_sym_9536 _ E.y (ψ ((n : aux_sym_10545 g) * h_step_55704 o))
      rw [map_mul, map_natCast]
      exact aux_sym_10705 (aux_lem_6301 hG h_step_32240 E (aux_sym_10705 (h_step_32261 (some (.inr o))) (hsG 4)) hnle)
        ((hG.aux_le_lem_9759 2 le_rfl).trans (hle (by norm_num)))
    · change aux_sym_9536 _ E.y (ψ ((m i d : aux_sym_10545 g) * fr i d))
      rw [map_mul, map_natCast]
      exact aux_sym_10705 (aux_lem_6301 hG h_step_32240 E (aux_sym_10705 (h_step_47184 i d) (hG.aux_sym_582 3 K))
        (h_step_30578 i d)) (((hG.aux_le_lem_9759 2 (le_refl (G^[3] K))).trans (hG.aux_le_lem_9759 5 hK)).trans
          (hle (by norm_num)))
    · exact aux_sym_10705 (hsize l) (hsG 12)
  · rintro (_ | (f | E') | ⟨i, d⟩)
    · exact Nat.zero_le _
    · change auxDef_4242 g ≤ _
      have hg : g ≤ s := by omega
      have h1 : auxDef_4242 g ≤ (s + 2) * (s + 2) := by
        have := Nat.div_le_self (g * (g + 1)) 2
        simp only [auxDef_4242]
        nlinarith
      exact h1.trans ((hG.aux_sym_351 (i := 1) (hG.aux_le_lem_2123 s) (hG.aux_le_lem_2123 s)).trans (hle (by norm_num)))
    · change g + 2 ≤ _
      exact (by omega : g + 2 ≤ s + 2).trans ((hG.aux_le_lem_2123 s).trans (hle (by norm_num : 1 ≤ 12)))
    · exact d.2.le.trans (hK.trans (hle (by norm_num)))
  · intro l
    obtain ⟨q', h1, h2, h3⟩ := h_step_9846 l
    refine ⟨q', h1, h2, RingHom.mem_ker.2 ?_⟩
    rw [aeval_eval_of_mvpoly_lem_18]
    exact h3
  · exact ⟨n, aux_sym_1930, hnle.trans (hle (by norm_num)), fun f => ⟨.inr (.inl (.inl f)), rfl⟩,
      fun E' => ⟨.inr (.inl (.inr E')), rfl⟩⟩

end aux_sym_5167.aux_sym_6953.AuxNs5683
