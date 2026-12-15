import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.MatrixLinear.MatrixLinearNs1516SumEq530
import Proofs.PolynomialRings.PolynomialRingsNs1792PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs326FinrankNatDeg
import Proofs.PolynomialRings.PolynomialRingsNs2036PolynomialRingsEq

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial Module Arithmetic2.V.EffectiveForm PolynomialRingsNs966
private theorem artin_galois_iff_lem_878 {K F M : Type} [Field K] [Field F] [Field M] [Algebra F M] (z : ArtinGaloisDefsNs6 K M)
    (E : IntermediateField F M) : ∃ z' : ArtinGaloisDefsNs6 K E, (∀ y, y ∈ z'.A ↔ y ∈ z.A ∧ z.val y ∈ E) ∧
      ∀ y ∈ z'.A, ((z'.val y : E) : M) = z.val y := by
  classical
  let B : Subring z.A := (E.toSubalgebra.toSubring).comap z.φ
  let e := B.equivMapOfInjective z.A.subtype Subtype.val_injective
  let h_mem_hyp_1896 : B →+* E := (z.φ.comp B.subtype).codRestrict E (fun b => Subring.mem_comap.mp b.2)
  have zmodDef_48 : ∀ {y : K} (hy : y ∈ z.A), z.val y = z.φ ⟨y, hy⟩ := fun hy => by simp [ArtinGaloisDefsNs6.val, hy]
  refine ⟨⟨B.map z.A.subtype, h_mem_hyp_1896.comp e.symm.toRingHom⟩, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.2, ?_⟩
      show z.val (b : K) ∈ E
      rw [zmodDef_48 b.2]
      simpa [B] using hb
    · rintro ⟨hy, h_submodule_mem_hyp_62⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [zmodDef_48 hy] at h_submodule_mem_hyp_62
      exact h_submodule_mem_hyp_62
  · intro y hy
    have hyA : y ∈ z.A := by
      obtain ⟨b, -, rfl⟩ := hy
      exact b.2
    have hb : ((e.symm ⟨y, hy⟩ : B) : z.A) = ⟨y, hyA⟩ := by
      apply Subtype.ext
      have := Subring.coe_equivMapOfInjective_apply B z.A.subtype Subtype.val_injective (e.symm ⟨y, hy⟩)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    have h1 : (⟨B.map z.A.subtype, h_mem_hyp_1896.comp e.symm.toRingHom⟩ : ArtinGaloisDefsNs6 K E).val y = h_mem_hyp_1896 (e.symm ⟨y, hy⟩) := by
      simp [ArtinGaloisDefsNs6.val, hy]
    rw [h1, zmodDef_48 hyA]
    show z.φ ((e.symm ⟨y, hy⟩ : B) : z.A) = z.φ ⟨y, hyA⟩
    rw [hb]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 a P) (hab : a ≤ b) :
    Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem abelian_heights_prop_lem_178 {σ R : Type} [CommRing R] {a b : ℕ} {t : σ → R} (h : Exceptional a t)
    (hab : a ≤ b) : Exceptional b t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hab, hz⟩

private theorem artin_galois_prop_lem_3028 {ι R : Type} [CommRing R] {a b : ℕ} {y : ι → R} {x : R} (h : AlgOfSize a y x)
    (hab : a ≤ b) : AlgOfSize b y x :=
  abelian_heights_prop_lem_178 h hab

private theorem witt_subspace_eq_of_mvpoly_poly_lem_132 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : σ → R)
    (P : MvPolynomial σ ℤ) : aeval (f ∘ x) P = f (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_66 {σ R : Type} [CommRing R] (A : Subring R) (x : σ → R) (hx : ∀ i, x i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval x P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem A a]
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact A.mul_mem hp (hx i)

private theorem matrix_linear_prop_of_inj_lem {σ F M : Type} [Field F] [Field M] {a : ℕ} {t : σ → F}
    (f : F →+* M) (h : Exceptional a (f ∘ t)) : Exceptional a t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨H, h0, hb, f.injective ?_⟩
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_132, hz, map_zero]

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le (fun x => combinatorics_graph_le_lem_1332 hG x) k b : b ≤ G^[k] b)

private theorem polynomial_rings_eq_zero_lem_312 {K M : Type} [Field K] [Field M] (z : ArtinGaloisDefsNs6 K M) : z.val 0 = 0 := by
  simp only [ArtinGaloisDefsNs6.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ


theorem artin_galois_eq_lem_4082 : IsWittSubspaceEqPred1354 := by
  intro hD hE h_eq_hyp_4406 G G' hL hS hC hV s e n F _ _ t hns artin_galois_eq_lem_7136 hex
  have hG := hL.1
  have coreArithmeticDef_2274 : ∀ b, b ≤ G b := combinatorics_graph_le_lem_1332 hG
  have h_step_hyp_28920 : ∀ b, b ≤ G' b := fun b =>
    (combinatorics_graph_le_lem_1586 hG (Nat.zero_le 99) b).trans (hL.2 b)
  have h_step_hyp_2120 : G (G e) ≤ G' e := (combinatorics_graph_le_lem_1586 hG (by norm_num : 2 ≤ 99) e).trans (hL.2 e)
  have h2s : G (G s) ≤ G' s := (combinatorics_graph_le_lem_1586 hG (by norm_num : 2 ≤ 99) s).trans (hL.2 s)
  have h_le_hyp_4708 : G s ≤ G e := hG.1 artin_galois_eq_lem_7136
  set e' := max e (G s) with matrix_linear_eq_zero_lem_1192
  have h_le_hyp_10654 : e' ≤ G e := max_le (coreArithmeticDef_2274 e) h_le_hyp_4708
  have h_le_hyp_8314 : G e' ≤ G' e := (hG.1 h_le_hyp_10654).trans h_step_hyp_2120
  have hee' : e ≤ e' := le_max_left _ _
  have h_le_hyp_11520 : G s ≤ e' := le_max_right _ _
  have hs1 : 1 ≤ s := by omega
  have val_fld_2938 : G 1 ≤ e' := (hG.1 hs1).trans h_le_hyp_11520
  have h_le_hyp_14268 : s ≤ e' := artin_galois_eq_lem_7136.trans hee'
  obtain ⟨K, _, _, τ, hτ, hfg, r, w, hr, hw, h_step_hyp_8784, hgen, hlift⟩ := PolynomialRingsNs2036.PolynomialRingsStruct102 G hC s n hns.le
  obtain ⟨CoreArithmeticNs1746, h_step_hyp_15350⟩ := MatrixLinearNs1516.schemes_curves_eq_of_deriv_lem_2 hD hE τ hτ
  let X : CoreArithmeticNs2252 n := ⟨K, τ, CoreArithmeticNs1746, hτ, h_step_hyp_15350, hfg⟩
  let Ω := AlgebraicClosure F
  let t' : Fin n → Ω := algebraMap F Ω ∘ t
  have h_not_hyp_74 : ∀ a ≤ G' e, ¬ Exceptional a t' := fun a ha h =>
    hex (abelian_heights_prop_lem_178 (matrix_linear_prop_of_inj_lem (algebraMap F Ω) h) ha)
  obtain ⟨z', h_eq_hyp_4402, h_ne_zero_hyp_186⟩ := h_eq_hyp_4406 n K Ω τ t' hτ.1
  have h_step_hyp_20206 : ∀ a ≤ G' e, ∀ f, AlgOfSize a τ f → f ∈ z'.A := fun a ha f hf => h_ne_zero_hyp_186 a (h_not_hyp_74 a ha) f hf
  have h0 : AlgOfSize 1 τ (0 : K) := by
    refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
    simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
  have h_mem_hyp_4058 : ∀ l, AlgOfSize (G 1) τ (τ l) :=
    (hS.1 { K := K, τ := Fin n, y := τ, indep := hτ.1 } 1 0 0 h0 h0).2.2.2.2.1
  obtain ⟨-, -, h_mem_hyp_500⟩ := hV e' n X Ω z' (hns.le.trans h_le_hyp_14268) (fun f hf => h_step_hyp_20206 _ h_le_hyp_8314 f hf)
  have h_step_hyp_59404 : z'.val ∘ τ = t' := funext fun l => (h_eq_hyp_4402 l).2
  have zmodDef_48 : ∀ P : MvPolynomial (Fin n) ℤ, z'.val (aeval τ P) = aeval t' P := fun P => by
    rw [((h_mem_hyp_500 (Fin n) τ fun l => artin_galois_prop_lem_3028 (h_mem_hyp_4058 l) val_fld_2938).1 P).1]
    exact congrArg (fun u => aeval u P) h_step_hyp_59404
  have hle : s ≤ G' e := artin_galois_eq_lem_7136.trans (h_step_hyp_28920 e)
  have h_eq_hyp_2502 : ∀ x : Ω, AlgOfSize s t' x → ∃ a, AlgOfSize s τ a ∧ z'.val a = x :=
    PolynomialRingsNs1792.schemes_curves_le_of_mvpoly_poly_lem τ z' s t' hlift (fun f hf => h_step_hyp_20206 s hle f hf) zmodDef_48 (h_not_hyp_74 s hle)
  let h_step_hyp_444 : Set Ω := Set.range (fun i => z'.val (w i))
  have h_step_hyp_35812 : ∀ i, AlgOfSize s t' (z'.val (w i)) := by
    intro i
    obtain ⟨H, h_ne_zero_hyp_280, hb, hz⟩ := hw i
    refine ⟨H, h_ne_zero_hyp_280, hb, ?_⟩
    have sumDef_588 : ∀ o : Option (Fin n), AlgOfSize e' X.τ (o.elim (w i) τ) := by
      intro o
      cases o with
      | none => exact artin_galois_prop_lem_3028 (hw i) h_le_hyp_14268
      | some l => exact artin_galois_prop_lem_3028 (h_mem_hyp_4058 l) val_fld_2938
    have key := ((h_mem_hyp_500 (Option (Fin n)) (fun o => o.elim (w i) τ) sumDef_588).1 H).1
    have h_eq_hyp_9734 : (fun o : Option (Fin n) => o.elim (z'.val (w i)) t') = z'.val ∘ fun o => o.elim (w i) τ := by
      funext o
      cases o with
      | none => rfl
      | some l => exact (h_eq_hyp_4402 l).2.symm
    rw [h_eq_hyp_9734, ← key]
    change z'.val (aeval (fun o : Option (Fin n) => o.elim (w i) τ) H) = 0
    rw [hz, polynomial_rings_eq_zero_lem_312]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ v ∈ h_step_hyp_444, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → y ∈ h_step_hyp_444 := by
    rintro v ⟨i, rfl⟩
    obtain ⟨q, polynomial_rings_eq_lem_1442, h_step_hyp_9328, hqv, h_step_hyp_36240⟩ :=
      PolynomialRingsNs1792.poly_eq_zero_of_nat_deg_lem t (fun h => hex (abelian_heights_prop_lem_178 h hle)) _ (h_step_hyp_35812 i)
    refine ⟨q, polynomial_rings_eq_lem_1442, h_step_hyp_9328, hqv, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := h_eq_hyp_2502 y (h_step_hyp_36240 y hy)
    obtain ⟨j, rfl⟩ := h_step_hyp_8784 a ha
    exact ⟨j, rfl⟩
  obtain ⟨h_finite_hyp_38, h_eq_hyp_8870, IsPolyCoeffNatDegLePred6⟩ := ArtinGaloisNs326.galois_finrank_le_of_poly_nat_deg_lem h_step_hyp_444 (Set.finite_range _) s witt_subspace_prop_of_mvpoly_poly_lem_138
  set E := IntermediateField.adjoin F h_step_hyp_444 with h_step_hyp_46612
  have := h_finite_hyp_38
  have hNF : NumberField E :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F E }
  obtain ⟨z, hmem, h_ideal_hyp_2⟩ := artin_galois_iff_lem_878 z' E
  have h_mem_hyp_2968 : ∀ f, AlgOfSize e' τ f → z'.val f ∈ E := by
    intro f hf
    have hc := (h_mem_hyp_500 (Fin r) w (fun i => artin_galois_prop_lem_3028 (hw i) h_le_hyp_14268)).2 (by simpa using hr.trans h_le_hyp_11520) f
      (by rw [hgen]; trivial) hf
    have hsub : Subfield.closure (Set.range (z'.val ∘ w)) ≤ E.toSubfield :=
      Subfield.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin F h_step_hyp_444 ⟨i, rfl⟩)
    exact hsub hc
  have h_mem_hyp_2816 : ∀ f, AlgOfSize e τ f → f ∈ z.A := fun f hf =>
    (hmem f).2 ⟨h_step_hyp_20206 e (h_step_hyp_28920 e) f hf, h_mem_hyp_2968 f (artin_galois_prop_lem_3028 hf hee')⟩
  have h_step_hyp_21340 : ∀ l, τ l ∈ z.A := fun l =>
    (hmem _).2 ⟨(h_eq_hyp_4402 l).1, by rw [(h_eq_hyp_4402 l).2]; exact E.algebraMap_mem (t l)⟩
  have h_le_hyp_5570 : z.val ∘ τ = algebraMap F E ∘ t :=
    funext fun l => Subtype.ext (by rw [Function.comp_apply, h_ideal_hyp_2 _ (h_step_hyp_21340 l), (h_eq_hyp_4402 l).2]; rfl)
  have h_step_hyp_24610 : ∀ P : MvPolynomial (Fin n) ℤ, aeval t' P = algebraMap F Ω (aeval t P) := fun P =>
    witt_subspace_eq_of_mvpoly_poly_lem_132 (algebraMap F Ω) t P
  have h_step_hyp_17484 : ∀ P : MvPolynomial (Fin n) ℤ, aeval τ P ∈ z.A := fun P =>
    (hmem _).2 ⟨polynomial_rings_mem_of_mvpoly_poly_lem_66 z'.A τ (fun l => (h_eq_hyp_4402 l).1) P,
      by rw [zmodDef_48, h_step_hyp_24610]; exact E.algebraMap_mem _⟩
  have h_step_hyp_11730 : ∀ P : MvPolynomial (Fin n) ℤ, z.val (aeval τ P) = algebraMap F E (aeval t P) := fun P =>
    Subtype.ext (by rw [h_ideal_hyp_2 _ (h_step_hyp_17484 P), zmodDef_48, h_step_hyp_24610]; rfl)
  have h_step_hyp_39692 : h_step_hyp_444.ncard ≤ r := by
    have := Set.ncard_image_le (s := (Set.univ : Set (Fin r))) (f := fun i => z'.val (w i)) (Set.toFinite _)
    rwa [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have h_step_hyp_35106 : finrank F E ≤ G' s := by
    calc finrank F E ≤ s ^ h_step_hyp_444.ncard := IsPolyCoeffNatDegLePred6
      _ ≤ s ^ r := Nat.pow_le_pow_right hs1 h_step_hyp_39692
      _ ≤ s ^ G s := Nat.pow_le_pow_right hs1 hr
      _ ≤ (G s + 2) ^ (G s + 2) :=
        (Nat.pow_le_pow_left (by linarith [coreArithmeticDef_2274 s]) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G s) := hG.2 (G s)
      _ ≤ G' s := h2s
  have h_step_hyp_3576 : ∀ i, w i ∈ z.A := fun i => h_mem_hyp_2816 _ (artin_galois_prop_lem_3028 (hw i) artin_galois_eq_lem_7136)
  have himage : E.val '' Set.range (z.val ∘ w) = h_step_hyp_444 := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (h_ideal_hyp_2 _ (h_step_hyp_3576 i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, h_ideal_hyp_2 _ (h_step_hyp_3576 i)⟩
  have val_fld_1804 : X.Over z F (G' s) := by
    refine ⟨hns.le.trans (h_step_hyp_28920 s), fun l => ⟨t l, ?_⟩, r, w,
      ⟨hr.trans ((coreArithmeticDef_2274 (G s)).trans h2s), fun i => artin_galois_prop_lem_3028 (hw i) (h_step_hyp_28920 s)⟩, hgen, ?_⟩
    · exact (congrFun h_le_hyp_5570 l).symm
    · apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val, himage]
  have h_step_hyp_19984 : X.ConvexMeasureNs16 z.val s := by
    intro L _ ρ x hx
    let h_step_hyp_34080 : ArtinGaloisDefsNs6 K L := ⟨z.A, ρ.comp z.φ⟩
    have hzρ : ∀ y, h_step_hyp_34080.val y = ρ (z.val y) := by
      intro y
      by_cases hy : y ∈ z.A
      · simp [ArtinGaloisDefsNs6.val, hy, h_step_hyp_34080]
      · simp [ArtinGaloisDefsNs6.val, hy, h_step_hyp_34080]
    have h_step_hyp_59096 : ρ ∘ z.val ∘ τ = (ρ.comp (algebraMap F E)) ∘ t := by
      rw [h_le_hyp_5570]
      rfl
    obtain ⟨a, ha, hax⟩ := PolynomialRingsNs1792.schemes_curves_le_of_mvpoly_poly_lem τ h_step_hyp_34080 s (ρ ∘ z.val ∘ τ) hlift
      (fun f hf => h_mem_hyp_2816 f (artin_galois_prop_lem_3028 hf artin_galois_eq_lem_7136))
      (fun P => by rw [hzρ, h_step_hyp_11730, h_step_hyp_59096, witt_subspace_eq_of_mvpoly_poly_lem_132]; rfl)
      (by rw [h_step_hyp_59096]; exact fun h => hex (abelian_heights_prop_lem_178 (matrix_linear_prop_of_inj_lem _ h) hle)) x hx
    exact ⟨a, ha, by rw [← hzρ]; exact hax⟩
  exact ⟨X, E, inferInstance, hNF, inferInstance, z, h_eq_hyp_8870, h_step_hyp_35106, val_fld_1804, h_mem_hyp_2816, h_le_hyp_5570,
    fun L _ ρ x hx => hlift L ρ x hx, h_step_hyp_19984⟩

end Arithmetic2.MilnorWood.Cone
