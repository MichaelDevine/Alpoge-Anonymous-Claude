import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule5
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.General.AuxLemmas26

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs5053
open Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528 aux_sym_1872 aux_sym_646)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_iff_lem_1205 prod_eq_lem_56)
open AuxNs5267.aux_sym_9203.aux_sym_3759 (alg_hom_eq_lem_127 aux_lem_27184 eventually_prod_eq_of_submodule_lem prime_eventually_lem prod_mem_of_submodule_finset_lem_2 aux_eq_lem_8509)
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_5923 {K : Type} [Field K] [Algebra aux_sym_7787 K] (h : AuxNs15 aux_sym_7787 K) : aux_sym_7723 aux_sym_7787 K :=
  { aux_sym_7755 aux_sym_7787 K with
    fg := h
    reg := fun a p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem aux_sym_53 {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : AuxStruct153 z D) : aux_sym_2504 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.aux_decl_321⟩
theorem aux_sym_299 {S : Type} [CommSemiring S] (M B K : S) (m q A j : ℕ) : (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * (M ^ (1 + A * m) * K * B ^ (q * (m + 2) * A)) =
    B ^ (q * ((m + 2) * (j + A))) * (M ^ ((m + 1) * j + (1 + A * m)) * K) := by ring
section
variable {k Ω R L I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L)
abbrev pm (F : Submodule Ω R) : Submodule Ω L := ∏ i, F.map (ι i).toLinearMap
theorem eq_of_submodule_lem_52 (F K : Submodule Ω R) (n : ℕ) : pm ι (F ^ n * K) = pm ι F ^ n * pm ι K := by
  simp only [pm, Submodule.map_mul, Submodule.map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
theorem prod_eq_of_submodule_lem (F : Submodule Ω R) : pm ι F = span Ω {a | ∃ f : I → R, (∀ i, f i ∈ F) ∧ a = ∏ i, ι i (f i)} := by
  have : pm ι F = ∏ i, span Ω (ι i '' F) := Finset.prod_congr rfl fun i _ => (span_eq (F.map (ι i).toLinearMap)).symm
  rw [this, Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨f, p, e⟩ => ?_, fun ⟨f, p, e⟩ => ⟨_, fun i => ⟨_, p i, rfl⟩, e.symm⟩⟩
  choose c q r using p
  exact ⟨c, q, e.symm.trans (Finset.prod_congr rfl fun i _ => (r i).symm)⟩
variable [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L]
variable (k Ω L) in
def ex : Submodule k L →* Submodule Ω L where
  toFun A := span Ω A
  map_one' := by
    show span Ω ((1 : Submodule k L) : Set L) = 1
    rw [one_eq_span (R := k), span_span_of_tower, one_eq_span]
  map_mul' A B := by
    show span Ω ((A * B : Submodule k L) : Set L) = span Ω A * span Ω B
    rw [mul_eq_span_mul_set A B, span_span_of_tower, span_mul_span]
variable (Ω) in
theorem submodule_eq_lem_33 (M K : Submodule k L) (n : ℕ) : span Ω ((M ^ n * K : Submodule k L) : Set L) = span Ω (M : Set L) ^ n * span Ω (K : Set L) :=
  ((ex k Ω L).map_mul _ _).trans (congrArg (· * ex k Ω L K) ((ex k Ω L).map_pow _ _))
theorem aux_sym_216 {τ : Type} (t : τ → Ω) {M 𝒦 : Submodule k L} {V K : Submodule Ω R} (hM : span Ω (M : Set L) ≤ pm ι V) (hK : span Ω (𝒦 : Set L) = pm ι K) {e n : ℕ} {g : L}
    (h : g ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * (M ^ n * 𝒦)) : g ∈ pm ι (V ^ n * K) := by
  have a : g ∈ span Ω _ := subset_span h
  have b : span Ω (insert 1 (range (algebraMap Ω L ∘ t))) ≤ 1 := span_le.2 (by
    rintro _ (rfl | ⟨a, rfl⟩)
    exacts [Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem _])
  have c := mul_le_mul' (pow_le_pow_left' b e) (mul_le_mul' (pow_le_pow_left' hM n) hK.le)
  rw [one_pow, one_mul, ← eq_of_submodule_lem_52] at c
  refine c ?_
  have d := (submodule_eq_lem_33 Ω _ _ e).le a
  rwa [span_span_of_tower, submodule_eq_lem_33] at d
variable {A : ValuationSubring k} {B : ValuationSubring Ω} {S : ValuationSubring R} {T : ValuationSubring L}
variable (A B T) in
theorem aux_sym_8248 [aux_sym_9773 A B] [aux_sym_9773 B T] [aux_sym_9773 A T] : IsScalarTower (aux_sym_5292 A) (aux_sym_5292 B) (aux_sym_5292 T) := .of_algebraMap_eq fun c => by
  obtain ⟨c, rfl⟩ := aux_lem_27184 _ c
  rw [alg_hom_eq_lem_127, alg_hom_eq_lem_127, alg_hom_eq_lem_127, ← IsScalarTower.algebraMap_apply]
theorem aux_sym_6195 [aux_sym_9773 B S] [aux_sym_9773 B T] {j : R →ₐ[Ω] L} {j' : aux_sym_5292 S →ₐ[aux_sym_5292 B] aux_sym_5292 T} (h : ∀ g, j' (aux_sym_4713 _ g) = aux_sym_4713 _ (j g)) (E : Submodule Ω R) :
    (aux_sym_2528 B S E).map j'.toLinearMap = aux_sym_2528 B T (E.map j.toLinearMap) := by
  rw [aux_sym_2528, aux_sym_2528, Submodule.map_span, Submodule.map_coe, image_image, image_image]
  exact congrArg _ (image_congr fun g _ => h g)
end
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra aux_sym_7787 Ω] [Algebra Ω R] [Algebra aux_sym_7787 R] [Algebra Ω L] [Algebra aux_sym_7787 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] {W : aux_sym_7879 aux_sym_7787} {ι : I → R →ₐ[Ω] L}
theorem prod_eq_of_submodule_alg_hom_lem {p : ℕ} [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Ω p) (W L p)] {ι' : I → aux_sym_5292 (W R p) →ₐ[aux_sym_5292 (W Ω p)] aux_sym_5292 (W L p)} (h : ∀ i g, ι' i (aux_sym_4713 _ g) = aux_sym_4713 _ (ι i g))
    (h' : ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p) {V : Submodule Ω R} {F : Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p))} (l : F ≤ aux_sym_2528 _ _ V) :
    span (aux_sym_5292 (W Ω p)) {a | ∃ g : I → R, (∀ i, g i ∈ aux_decl_159 W V p F) ∧ a = aux_sym_4713 (W L p) (∏ i, ι i (g i))} = pm ι' F := by
  rw [prod_eq_of_submodule_lem]
  congr 1
  ext a
  refine ⟨fun ⟨g, q, e⟩ => ⟨fun i => aux_sym_4713 _ (g i), fun i => (q i).2.2, ?_⟩, fun ⟨f, q, e⟩ => ?_⟩
  · rw [e, prod_eq_lem_56 _ fun i => h' i _ (q i).2.1]
    exact Finset.prod_congr rfl fun i _ => (h i _).symm
  · choose g a1 a2 a3 using fun i => aux_iff_lem_1205.1 (l (q i))
    refine ⟨g, fun i => ⟨a1 i, a2 i, show aux_sym_4713 _ (g i) ∈ F by rw [a3]; exact q i⟩, ?_⟩
    rw [e, prod_eq_lem_56 _ fun i => h' i _ (a2 i)]
    exact Finset.prod_congr rfl fun i _ => by rw [← h, a3]
variable [IsScalarTower aux_sym_7787 Ω R] [IsScalarTower aux_sym_7787 Ω L] [aux_sym_7723 aux_sym_7787 Ω] [aux_sym_7723 aux_sym_7787 R] [aux_sym_7723 aux_sym_7787 L]
variable (Ω R L) in
theorem eventually_nonempty_lem (hW : aux_sym_22 W) : ∀ᶠ p in aux_sym_8188, Nonempty (aux_sym_9773 (W aux_sym_7787 p) (W Ω p)) ∧ Nonempty (aux_sym_9773 (W aux_sym_7787 p) (W R p)) ∧ Nonempty (aux_sym_9773 (W aux_sym_7787 p) (W L p)) ∧
    Nonempty (aux_sym_9773 (W Ω p) (W R p)) ∧ Nonempty (aux_sym_9773 (W Ω p) (W L p)) := by
  filter_upwards [(aux_sym_6199 W hW aux_sym_7787 Ω).1, (aux_sym_6199 W hW aux_sym_7787 R).1, (aux_sym_6199 W hW aux_sym_7787 L).1, (aux_sym_6199 W hW Ω R).1, (aux_sym_6199 W hW Ω L).1] with p a b c d e using ⟨a.1, b.1, c.1, d.1, e.1⟩
variable (ι) in
theorem hom (hW : aux_sym_22 W) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Ω p) (W L p)], ∃ ι' : I → aux_sym_5292 (W R p) →ₐ[aux_sym_5292 (W Ω p)] aux_sym_5292 (W L p),
    (∀ i g, ι' i (aux_sym_4713 _ g) = aux_sym_4713 _ (ι i g)) ∧ ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p := by
  have hι : ∀ i, ∀ᶠ p in aux_sym_8188, ∃ β, aux_sym_1872 (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower aux_sym_7787 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars aux_sym_7787).commutes c).symm
    exact (aux_sym_6199 W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.aux_sym_2756⟩
  filter_upwards [eventually_all.2 hι] with p hβ _ _
  choose β hβ using hβ
  exact ⟨fun i => ⟨β i, fun c => by
    obtain ⟨c, rfl⟩ := aux_lem_27184 _ c
    rw [alg_hom_eq_lem_127, alg_hom_eq_lem_127]
    exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2, fun i g m => ValuationSubring.mem_comap.1 ((hβ i).1.ge m)⟩
theorem eventually_eq_of_submodule_lem (hW : aux_sym_22 W) {U : Submodule aux_sym_7787 L} (f : U.FG) (j : ℕ) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W aux_sym_7787 p) (W L p)], aux_sym_2528 (W aux_sym_7787 p) (W L p) (U ^ j) = aux_sym_2528 _ _ U ^ j := by
  filter_upwards [eventually_prod_eq_of_submodule_lem aux_sym_6199 hW (Finset.range j) fun _ => f] with p a _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
variable (Ω) in
theorem eventually_eq_of_submodule_lem_2 (hW : aux_sym_22 W) {U : Submodule aux_sym_7787 L} (f : U.FG) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W aux_sym_7787 p) (W Ω p)] [aux_sym_9773 (W aux_sym_7787 p) (W L p)] [aux_sym_9773 (W Ω p) (W L p)],
    span (aux_sym_5292 (W Ω p)) (aux_sym_2528 (W aux_sym_7787 p) (W L p) U : Set (aux_sym_5292 (W L p))) = aux_sym_2528 _ _ (span Ω (U : Set L)) := by
  obtain ⟨s, rfl⟩ := f
  filter_upwards [(aux_sym_6199 W hW aux_sym_7787 L).2.2.1 s s.finite_toSet, (aux_sym_6199 W hW Ω L).2.2.1 s s.finite_toSet] with p a b _ _ _
  have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W L p)
  rw [a.1, span_span_of_tower, span_span_of_tower, b.1]
variable (ι) in
theorem alg_hom_eventually_eq_of_submodule_lem (hW : aux_sym_22 W) {V : Submodule Ω R} (f : V.FG) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Ω p) (W L p)] (ι' : I → aux_sym_5292 (W R p) →ₐ[aux_sym_5292 (W Ω p)] aux_sym_5292 (W L p)),
    (∀ i g, ι' i (aux_sym_4713 _ g) = aux_sym_4713 _ (ι i g)) → aux_sym_2528 (W Ω p) (W L p) (pm ι V) = pm ι' (aux_sym_2528 _ _ V) := by
  filter_upwards [eventually_prod_eq_of_submodule_lem aux_sym_6199 hW Finset.univ fun i => f.map (ι i).toLinearMap] with p a _ _ ι' h
  exact Eq.trans a (Finset.prod_congr rfl fun i _ => (aux_sym_6195 (h i) V).symm)
theorem aux_sym_1814 [DecidableEq I] (aux_sym_8058 : submoduleAlgHomCardDef) (hW : aux_sym_22 W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : AuxStruct153 (k := aux_sym_7787) t D₀) (f₁ : AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : AuxStruct153 (k := aux_sym_7787) (Z t y ι) D₂) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W aux_sym_7787 p) (W Ω p)] [aux_sym_9773 (W aux_sym_7787 p) (W R p)] [aux_sym_9773 (W aux_sym_7787 p) (W L p)] [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Ω p) (W L p)],
    (∃ C, AuxNs720 p (aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C) ∧ (∃ C', AuxNs720 p (aux_sym_4713 (W L p) ∘ Z t y ι) C') ∧ ∀ (ι' : I → aux_sym_5292 (W R p) →ₐ[aux_sym_5292 (W Ω p)] aux_sym_5292 (W L p)),
      (∀ i g, ι' i (aux_sym_4713 _ g) = aux_sym_4713 _ (ι i g)) → ∀ C C', AuxNs720 p (aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → AuxNs720 p (aux_sym_4713 (W L p) ∘ Z t y ι) C' →
        ∀ Θ F : Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)), (∀ g ∈ Θ, C g ∈ F) → (∀ g ∈ pm ι' Θ, C' g ∈ pm ι' F) ∧ ∀ G : Submodule (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W L p)),
          AuxNs5705 p (aux_sym_4713 _ ∘ y) C Θ F → span (aux_sym_5292 (W Ω p)) (G : Set (aux_sym_5292 (W L p))) = pm ι' Θ → span (aux_sym_5292 (W Ω p)) (C' '' (span (aux_sym_5292 (W aux_sym_7787 p))
            (insert 1 (range (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p)) ∘ aux_sym_4713 _ ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = pm ι' F := by
  filter_upwards [(aux_sym_6815 W hW Ω Ω).2 _ _ D₀ (aux_sym_53 f₀), (aux_sym_6815 W hW R R).2 _ _ D₁ (aux_sym_53 f₁), (aux_sym_6815 W hW L L).2 _ _ D₂ (aux_sym_53 f₂), (aux_sym_6199 W hW aux_sym_7787 L).1, prime_eventually_lem] with p a b c o pp _ _ _ _ _
  obtain ⟨-, _, _⟩ := o
  obtain ⟨E₀, g₀, -⟩ := a
  obtain ⟨E₁, g₁, -⟩ := b
  obtain ⟨E₂, g₂, -⟩ := c
  refine ⟨aux_sym_646 p (aux_sym_5292 (W aux_sym_7787 p)) _ _ _ E₁ pp g₁, aux_sym_646 p (aux_sym_5292 (W aux_sym_7787 p)) _ _ _ E₂ pp g₂, fun ι' h C C' hC hC' Θ F cl => ?_⟩
  have e1 : aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) ∘ aux_sym_4713 _ ∘ t) (aux_sym_4713 _ ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(alg_hom_eq_lem_127 _ _).symm, rfl]
  have e2 : aux_sym_4713 (W L p) ∘ Z t y ι = Z (aux_sym_4713 _ ∘ t) (aux_sym_4713 _ ∘ y) ι' := funext fun i => by
    rcases i with i | i
    exacts [(alg_hom_eq_lem_127 _ _).symm, (h _ _).symm]
  have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W R p)
  have := aux_sym_8248 (W aux_sym_7787 p) (W Ω p) (W L p)
  rw [e1] at g₁ hC
  rw [e2] at hC'
  exact aux_sym_8058 p (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) τ κ (aux_sym_4713 _ ∘ t) (aux_sym_4713 _ ∘ y) E₀ E₁ C pp g₀ g₁ hC Θ F cl (aux_sym_5292 (W L p)) I ι' C' hC'
end
end aux_sym_9017.AuxNs5053
