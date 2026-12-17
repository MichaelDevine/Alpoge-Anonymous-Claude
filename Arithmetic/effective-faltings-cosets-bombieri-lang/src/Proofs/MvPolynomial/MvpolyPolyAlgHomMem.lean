module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.MvPolynomial.MvpolyPolyAlgHom30
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation50
public import Proofs.MvPolynomial.MvpolyPolyRingHomIff3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3869
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem sum_mem_of_finset_lem_22 {S : AuxNs1802} {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    [IsScalarTower S.k S.E M] {H : AddSubgroup (S.G.AuxStruct13 S.E)} {ι : Type} (s : Finset ι) (f : ι → S.G.AuxStruct13 M)
    {a₀ : S.G.AuxStruct13 M} (h₀ : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) a₀)
    (hf : ∀ i ∈ s, S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (f i)) :
    S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (∑ i ∈ s, f i) := by
  have h0 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (0 : S.G.AuxStruct13 M) := by
    simpa using AuxNs6488.MvpolyPolyNs65.aux_lem_31734 S H h₀ h₀
  refine Finset.sum_induction f (fun a => S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) a) (fun a b ha hb => ?_) h0 hf
  simpa using AuxNs6488.MvpolyPolyNs65.aux_lem_31734 S H ha
    (AuxNs6488.MvpolyPolyNs65.aux_lem_31734 S H h0 hb)

theorem aux_lem_23307 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (h_step_12641 : mvpolyPolyFinsetDef_24 G) (S : AuxNs1802) {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.AuxStruct13 K₀} {h_step_41578 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} {T₀ : Finset (Fin (S.r + 1))}
    (aux_sym_5944 : S.AuxNs3565 g Z h_step_41578 ζ T₀) (h_step_18853 : S.aux_sym_2671 Z = Set.univ) {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.AuxStruct13 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.AuxNs3565 g δ o b T) {H : AddSubgroup (S.G.AuxStruct13 S.E)}
    (hH : S.aux_sym_2671 δ = H) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω] :
    ∃ (n : ℕ) (Ψ : S.G.AuxStruct13 Ω) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → Ω), 0 < n ∧ n ≤ G^[5] g ∧
      S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E))
        (n • S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z - Ψ) ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.AuxStruct13 S.E), s ∈ H →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
            (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω s →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) ∧
      S.ω.auxDef_5983 o' y ∧ Ψ.AuxNs346 y ∧ ∀ l, aux_sym_9536 (G^[3 * n + 10] g) (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l) := by
  classical
  obtain ⟨_, hD, -⟩ := id hS
  have h_step_47391 : S.r + 1 ≤ g := hD.2.2.2.1
  have h_step_50180 : AuxNs32.aux_sym_309 G := hT.1.2.1
  have h_step_51424 : AuxNs32.auxDef_13 G := hT.1.2.2.2.2.2.2.2.2.1
  set h_step_53795 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z
  set x : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with h_step_5469
  have hx : h_step_53795.AuxNs346 x := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) aux_sym_5944.2.1
  have hxo : x h_step_41578 = 1 := by simp [h_step_5469, aux_sym_5944.1.2.1]
  have aux_sym_398 : ∀ p : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x p = algebraMap K₀ Ω (aeval ζ p) := fun p =>
    (AuxNs6488.aeval_eq_of_mvpoly_ring_hom_lem_11 (algebraMap K₀ Ω) ζ p).symm
  obtain ⟨R, K₁, _, _, _, κ, hR, aux_sym_8119⟩ := h_step_12641 S g θ hS K₀ Z h_step_41578 ζ T₀ aux_sym_5944 h_step_18853 L δ o b T hδ
  have hlc : ∀ l, aeval x (R l).leadingCoeff ≠ 0 := fun l => by
    rw [aux_sym_398]
    exact (map_ne_zero _).2 (hR l).2
  obtain ⟨aux_sym_5102, hex⟩ := aux_sym_8119 Ω h_step_53795 x hx hxo
  have h_step_36033 : ∀ l, (R l).map (aeval x).toRingHom ≠ 0 := fun l h0 => by
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval x).toRingHom (hlc l)
    rw [h0, Polynomial.leadingCoeff_zero] at hlm
    exact hlc l hlm.symm
  set A : Set (S.G.AuxStruct13 Ω) :=
    {η | κ.AuxNs3351 S.E η ∧ δ.AuxNs3351 S.E (h_step_53795 - η) ∧ ∃ y, η.AuxNs346 y ∧ y h_step_41578 = 1}
  set U : Finset (Fin (S.r + 1) → Ω) :=
    Fintype.piFinset fun l => ((R l).map (aeval x).toRingHom).roots.toFinset with hU
  have hyU : ∀ η ∈ A, ∀ y, η.AuxNs346 y → y h_step_41578 = 1 → y ∈ U := by
    rintro η ⟨hκη, h_step_47612, -⟩ y hy hyo
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (h_step_36033 l), Polynomial.IsRoot, Polynomial.eval_map]
    exact aux_sym_5102 η y hκη h_step_47612 hy hyo l
  have aux_sym_8282 : ∀ η ∈ A, ∃ y, η.AuxNs346 y ∧ y h_step_41578 = 1 := fun η hη => hη.2.2
  choose! aux_sym_1371 h_step_52055 h_step_17993 using aux_sym_8282
  have hmaps : Set.MapsTo aux_sym_1371 A U := fun η hη => hyU η hη _ (h_step_52055 η hη) (h_step_17993 η hη)
  have hinj : Set.InjOn aux_sym_1371 A := fun η hη η' aux_sym_600 e =>
    AuxNs3590.AuxStruct13.AuxNs346.ext (h_step_52055 η hη) (e ▸ h_step_52055 η' aux_sym_600)
  have h_step_275 : A.Finite := Set.Finite.of_injOn hmaps hinj U.finite_toSet
  set Af := h_step_275.toFinset
  set Ψ := ∑ η ∈ Af, η
  have h_step_26132 : Af.card ≤ (G g) ^ (S.r + 1) := by
    calc Af.card = A.ncard := (Set.ncard_eq_toFinset_card A h_step_275).symm
      _ ≤ (U : Set (Fin (S.r + 1) → Ω)).ncard := Set.ncard_le_ncard_of_injOn aux_sym_1371 hmaps hinj U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ (G g) ^ (S.r + 1) := by
        rw [hU, Fintype.card_piFinset]
        refine (Finset.prod_le_pow_card _ _ _ fun l _ =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (hR l).1.1))).trans ?_
        simp
  have aux_sym_5406 : (G g) ^ (S.r + 1) ≤ G^[5] g := by
    have h1 : g ≤ G g := (hG.aux_sym_117 g).le
    calc (G g) ^ (S.r + 1) ≤ (G g + 2) ^ (G g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G g) := hG.2 _
      _ = G^[2] g := rfl
      _ ≤ G^[5] g := hG.aux_sym_3857 (by norm_num) le_rfl
  obtain ⟨h_step_565, y₀, h_step_18868, aux_sym_6035, hy0, h_step_7937⟩ := hex inferInstance hlc
  have aux_sym_6897 : h_step_565 ∈ Af := h_step_275.mem_toFinset.2 ⟨h_step_18868, aux_sym_6035, y₀, hy0, h_step_7937⟩
  have hn : 0 < Af.card := Finset.card_pos.2 ⟨h_step_565, aux_sym_6897⟩
  have h_step_56189 : ∀ η ∈ Af, S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (h_step_53795 - η) := fun η hη => by
    have h1 := (S.aux_iff_lem_537 δ (h_step_53795 - η)).2 (h_step_275.mem_toFinset.1 hη).2.1
    rwa [hH] at h1
  have aux_sym_446 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (Af.card • h_step_53795 - Ψ) := by
    have e : Af.card • h_step_53795 - Ψ = ∑ η ∈ Af, (h_step_53795 - η) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const]
    rw [e]
    exact sum_mem_of_finset_lem_22 Af _ (h_step_56189 h_step_565 aux_sym_6897) h_step_56189
  have hinv : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.AuxStruct13 S.E), s ∈ H →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_step_53795 = h_step_53795 + S.const Ω s →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ s hs h_step_28405
    set φ : Ω →ₐ[S.k] Ω := (σ : Ω →ₐ[S.E] Ω).restrictScalars S.k
    have hspec : ∀ P : S.G.AuxStruct13 Ω, P.AuxNs3351 S.E (S.G.map S.homogeneous φ P) := fun P =>
      AuxNs3590.AuxStruct13.aux_sym_1130 (AlgHom.id S.E Ω) Function.injective_id (σ : Ω →ₐ[S.E] Ω) P.1.rep
        (AuxNs3590.AuxStruct13.aux_lem_21389 P) (S.G.aux_lem_17408 S.homogeneous φ (AuxNs3590.AuxStruct13.aux_lem_21389 P))
    have hφA : ∀ η ∈ Af, S.G.map S.homogeneous φ η ∈ Af := by
      intro η hη
      obtain ⟨hκη, h_step_47612, y, hy, hyo⟩ := h_step_275.mem_toFinset.1 hη
      rw [h_step_275.mem_toFinset]
      have h_step_21150 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (S.G.map S.homogeneous φ (h_step_53795 - η)) := by
        have h1 := (S.aux_iff_lem_537 δ _).2 (h_step_47612.trans (hspec (h_step_53795 - η)))
        rwa [hH] at h1
      have h_step_8237 := AuxNs2887.aux_lem_31185 S H h_step_21150 (H.neg_mem hs)
      have e : S.G.map S.homogeneous φ (h_step_53795 - η) + S.const Ω (-s) = h_step_53795 - S.G.map S.homogeneous φ η := by
        rw [map_sub, h_step_28405, map_neg]
        abel
      rw [e] at h_step_8237
      refine ⟨hκη.trans (hspec η), (S.aux_iff_lem_537 δ _).1 (by rw [hH]; exact h_step_8237),
        fun l => φ (y l), S.G.aux_lem_17408 S.homogeneous φ hy, by simp [hyo]⟩
    have h_step_5657 : Af.image (S.G.map S.homogeneous φ) = Af :=
      Finset.eq_of_subset_of_card_le (fun a ha => by
          obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
          exact hφA η hη)
        (by rw [Finset.card_image_of_injective _ (S.G.aux_lem_266 S.homogeneous φ)])
    calc S.G.map S.homogeneous φ Ψ = ∑ η ∈ Af, S.G.map S.homogeneous φ η := map_sum _ _ _
      _ = ∑ η ∈ Af.image (S.G.map S.homogeneous φ), η :=
          (Finset.sum_image (f := fun a => a) fun a _ a' _ e => S.G.aux_lem_266 S.homogeneous φ e).symm
      _ = Ψ := by rw [h_step_5657]
  set aux_sym_10145 : T₀ → Ω := fun t => algebraMap K₀ Ω (ζ t)
  have hind : AlgebraicIndependent ℚ aux_sym_10145 := by
    have h1 : AlgebraicIndependent S.E aux_sym_10145 :=
      aux_sym_5944.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (IsScalarTower.toAlgHom S.E K₀ Ω).toRingHom.injective
    exact (AuxNs1802.aux_iff_lem_1309 S aux_sym_10145).1 h1
  let aux_sym_8165 : AuxNs1828 := { K := Ω, τ := T₀, y := aux_sym_10145, indep := hind }
  have hxs : ∀ l, aux_sym_9536 g aux_sym_10145 (x l) := fun l => by
    obtain ⟨P, hP0, hPb, hPz⟩ := aux_sym_5944.2.2.2 l
    refine ⟨P, hP0, hPb, ?_⟩
    have e : (fun o : Option T₀ => o.elim (x l) aux_sym_10145) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change aeval (fun o : Option T₀ => o.elim (x l) aux_sym_10145) P = 0
    rw [e]
    exact (AuxNs6488.aeval_eq_of_mvpoly_ring_hom_lem_11 (algebraMap K₀ Ω) _ P).symm.trans (by rw [hPz, map_zero])
  have hb1 : aux_sym_388 (G g) (1 : MvPolynomial (Fin (S.r + 1)) ℤ) := by
    have := (aux_lem_31905 (Fin (S.r + 1)) (Fin (S.r + 1)) (G g) (G g) 0 0).2.2.2.1 1
      (by simp [Nat.one_le_two_pow])
    simpa using this
  have h_step_36023 : ∀ l i, aux_sym_9536 (G (G g)) aux_sym_10145 (((R l).map (aeval x).toRingHom).coeff i) := fun l i => by
    rw [Polynomial.coeff_map]
    exact (h_step_50180 aux_sym_8165 (G g) (Fin (S.r + 1))).1 x _ (fun j => (hxs j).mono (hG.aux_sym_117 g).le)
      ⟨(R l).coeff i, 1, (hR l).1.2 i, hb1, by simp, by simp⟩
  have h_step_51307 : ∀ η ∈ Af, ∀ l, aux_sym_9536 (G^[4] g) aux_sym_10145 (aux_sym_1371 η l) := fun η hη l => by
    have aux_sym_600 := h_step_275.mem_toFinset.1 hη
    have hr : ((R l).map (aeval x).toRingHom).eval (aux_sym_1371 η l) = 0 := by
      rw [Polynomial.eval_map]
      exact aux_sym_5102 η _ aux_sym_600.1 aux_sym_600.2.1 (h_step_52055 η aux_sym_600) (h_step_17993 η aux_sym_600) l
    have aux_sym_8921 : ((R l).map (aeval x).toRingHom).natDegree ≤ G (G g) :=
      Polynomial.natDegree_map_le.trans ((hR l).1.1.trans (hG.aux_sym_117 (G g)).le)
    have h1 := aux_lem_26023 h_step_51424 aux_sym_8165 (h_step_36033 l) aux_sym_8921 (h_step_36023 l) hr
    refine h1.mono ?_
    have hm : 2 * G (G g) + 2 ≤ G (G (G g)) :=
      le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ G (G g) + 2)).trans (hG.2 _))
    exact hG.1 hm
  have aux_sym_2784 : S.AuxNs3915 (G^[4] g) θ := hS.mono (hG.aux_sym_582 4 g)
  obtain ⟨o', z, hz, h_step_37133, hzs⟩ := AuxNs1802.sum_exists_lem_3 S h_step_50180 hG aux_sym_2784 hind hn
    (fun i => (Af.equivFin.symm i : S.G.AuxStruct13 Ω)) (fun i => aux_sym_1371 (Af.equivFin.symm i))
    (fun i => h_step_52055 _ (h_step_275.mem_toFinset.1 (Af.equivFin.symm i).2))
    (fun i l => h_step_51307 _ (Af.equivFin.symm i).2 l)
  have h_step_28057 : ∑ i, (Af.equivFin.symm i : S.G.AuxStruct13 Ω) = Ψ := by
    rw [Equiv.sum_comp Af.equivFin.symm (fun a : Af => (a : S.G.AuxStruct13 Ω))]
    exact Finset.sum_coe_sort Af id
  rw [h_step_28057] at h_step_37133
  refine ⟨Af.card, Ψ, o', z, hn, h_step_26132.trans aux_sym_5406, aux_sym_446, hinv, hz, h_step_37133, fun l => (hzs l).mono ?_⟩
  rw [← Function.iterate_add_apply]
  exact hG.aux_sym_3857 (by omega) le_rfl

end AuxNs3019.AuxNs3294.AuxNs3869
