module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule27
public import Proofs.Finset.FinsetCardLt
public import Proofs.Finset.FinsetCoeffFinsuppMem
public import Proofs.Matrix.MatrixMod4
public import Mathlib.Algebra.DirectSum.Module

public section

noncomputable section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial AuxNs5437

variable {ι B : Type u} [CommRing B]

private lemma eq_of_mvpoly_coeff_lem_9 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvpolyRingHomDef_11 ι B p).coeff.support) : ∃ e ∈ p.support, auxDef_4238 ι e = a := by
  classical
  simpa [mvpolyRingHomDef_11] using Finsupp.mapDomain_support ha

private lemma of_mvpoly_finset_lem_16 (J : Finset ι) (p : MvPolynomial ι B) :
    AuxNs6681 J (mvpolyRingHomDef_11 ι B p) := by
  intro a ha i _
  obtain ⟨e, -, rfl⟩ := eq_of_mvpoly_coeff_lem_9 ha
  simp [auxDef_4238]

private lemma of_finset_lem_228 (J : Finset ι) : AuxNs6681 J (0 : auxDef_7772 ι B) := by
  intro a ha
  simp at ha

private lemma aux_lem_17718 [Fintype ι] (d : ℤ) :
    coeffSumDef_3 d (0 : auxDef_7772 ι B) := by
  intro a ha
  simp at ha

private lemma aux_injective_lem_78 : Function.Injective (auxDef_4238 ι) := by
  intro e e' h
  ext i
  simpa [auxDef_4238] using congrFun h i

private lemma aux_injective_lem_260 : Function.Injective (mvpolyRingHomDef_11 ι B) :=
  AddMonoidAlgebra.mapDomain_injective aux_injective_lem_78

private lemma aux_eq_lem_5526 [Finite ι] {g : auxDef_7772 ι B} (hg : AuxNs6681 ∅ g) :
    ∃ p, mvpolyRingHomDef_11 ι B p = g := by
  refine ⟨AddMonoidAlgebra.comapDomain _ aux_injective_lem_78 g,
    AddMonoidAlgebra.mapDomain_comapDomain ?_ _⟩
  intro a ha
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [auxDef_4238, hg a ha i (Finset.notMem_empty i)]

private lemma iff_of_mvpoly_lem_14 [Fintype ι] (p : MvPolynomial ι B) (d : ℤ) :
    coeffSumDef_3 d (mvpolyRingHomDef_11 ι B p) ↔
      p ∈ if 0 ≤ d then homogeneousSubmodule ι B d.toNat else ⊥ := by
  classical
  have hsupp : (mvpolyRingHomDef_11 ι B p).coeff.support = p.support.image (auxDef_4238 ι) :=
    Finsupp.mapDomain_support_of_injective aux_injective_lem_78 _
  have hsum (e : ι →₀ ℕ) : ∑ i, auxDef_4238 ι e i = (e.degree : ℤ) := by
    simp [auxDef_4238, Finsupp.degree_eq_sum]
  have aux_sym_8921 (e : ι →₀ ℕ) : e.degree = Finsupp.weight 1 e := by
    rw [Finsupp.degree_eq_weight_one]
    rfl
  simp only [coeffSumDef_3, hsupp, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hsum]
  split_ifs with hd
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun h e he => ?_, fun h e he => ?_⟩
    · have := h e (mem_support_iff.2 he)
      rw [← aux_sym_8921]
      omega
    · have := h (mem_support_iff.1 he)
      rw [← aux_sym_8921] at this
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h e he => ?_⟩
    · by_contra hp
      obtain ⟨e, he⟩ := support_nonempty.2 hp
      have := h e he
      omega
    · simp [h] at he

private def mvpolyLinearMapDef_2 (κ : Type*) : (κ → MvPolynomial ι B) →ₗ[B] κ → auxDef_7772 ι B :=
  LinearMap.pi fun l =>
    AddMonoidAlgebra.mapDomainLinearMap B B (auxDef_4238 ι) ∘ₗ LinearMap.proj l

private lemma eq_of_mvpoly_lem_142 {κ : Type*} (v : κ → MvPolynomial ι B) :
    mvpolyLinearMapDef_2 κ v = fun l => mvpolyRingHomDef_11 ι B (v l) :=
  rfl

private lemma eq_zero_of_finset_card_lem_2 {κ : Type*} {n : ℕ} {c : Finset ι → κ → auxDef_7772 ι B}
    (hc : AuxNs3712 n c) {J : Finset ι} (aux_sym_5952 : J.card ≠ n) : c J = 0 :=
  by_contra fun h => aux_sym_5952 (hc.card_eq J h)

private lemma eq_zero_of_finset_card_lem [Fintype ι] {κ : Type*} {n : ℕ}
    {c : Finset ι → κ → auxDef_7772 ι B} (hc : AuxNs3712 n c) (hn : Fintype.card ι < n) :
    c = 0 :=
  funext fun J => eq_zero_of_finset_card_lem_2 hc fun h => by
    have := Finset.card_le_univ J
    omega

private def linearMapFinsetDef_6 [LinearOrder ι] (M : Type*) [AddCommGroup M] [Module B M] :
    (Finset ι → M) →ₗ[B] Finset ι → M where
  toFun := finsetCardSumDef_6
  map_add' c c' := by
    ext J
    simp [finsetCardSumDef_6, Finset.sum_add_distrib]
  map_smul' b c := by
    ext J
    simp [finsetCardSumDef_6, Finset.smul_sum, smul_comm b]

private lemma card_eq_of_finset_lem_2 [LinearOrder ι] {M : Type*} [AddCommGroup M] (w : M)
    (J : Finset ι) : finsetCardSumDef_6 (Pi.single ∅ w) J = if J.card = 1 then w else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simp [finsetCardSumDef_6, Finset.filter_singleton]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne, smul_zero]
    intro he
    have h₁ := Finset.card_erase_of_mem hj
    have h₂ := Finset.card_pos.2 ⟨j, hj⟩
    rw [he, Finset.card_empty] at h₁
    omega

namespace AuxNs5437

variable (C : AuxNs5437 ι B)

private def matrixLinearMapFinsetDef : (Finset ι → Fin (C.rank 1) → auxDef_7772 ι B) →ₗ[B]
    Finset ι → Fin (C.rank 0) → auxDef_7772 ι B :=
  LinearMap.pi fun J =>
    ((Matrix.mulVecLin ((C.diff 0).map (mvpolyRingHomDef_11 ι B))).restrictScalars B) ∘ₗ LinearMap.proj J

private lemma eq_of_finset_lem_442 (e : Finset ι → Fin (C.rank 1) → auxDef_7772 ι B) :
    C.matrixLinearMapFinsetDef e = C.matrixFinsetDef_11 0 e :=
  rfl

variable [Fintype ι]

private lemma iff_of_finset_lem_23 {j : ℕ} {J : Finset ι} {d : ℤ}
    {v : Fin (C.rank j) → auxDef_7772 ι B} :
    v ∈ C.submoduleFinsetFinsuppDef j J d ↔ ∀ l, AuxNs6681 J (v l) ∧ coeffSumDef_3 (d - C.twist j l) (v l) :=
  Iff.rfl

private def submoduleFinsetCardDef (j n : ℕ) (m : ℤ) :
    Submodule B (Finset ι → Fin (C.rank j) → auxDef_7772 ι B) :=
  Submodule.pi Set.univ fun J => if J.card = n then C.submoduleFinsetFinsuppDef j J m else ⊥

variable {C} in
private lemma iff_of_finset_lem_55 {j n : ℕ} {m : ℤ}
    {c : Finset ι → Fin (C.rank j) → auxDef_7772 ι B} :
    c ∈ C.submoduleFinsetCardDef j n m ↔ AuxNs3712 n c ∧ AuxNs4429 (C.aux_decl_169 j m) c := by
  simp only [submoduleFinsetCardDef, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨⟨fun J aux_sym_5952 => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;> have hc := h J <;>
      split_ifs at hc with hn
    · exact hn
    · exact absurd ((Submodule.mem_bot B).1 hc) aux_sym_5952
    · exact (C.iff_of_finset_lem_23.1 hc l).1
    · simpa [(Submodule.mem_bot B).1 hc] using of_finset_lem_228 J
    · exact (C.iff_of_finset_lem_23.1 hc l).2
    · simpa [(Submodule.mem_bot B).1 hc] using aux_lem_17718 _
  · rintro ⟨hc, hh⟩ J
    split_ifs with hn
    · exact fun l => ⟨hc.aux_sym_7447 J l, hh J l⟩
    · exact (Submodule.mem_bot B).2 (eq_zero_of_finset_card_lem_2 hc hn)

private def submoduleComapDef_3 (n : ℕ) (m : ℤ) : Submodule B (C.submoduleFinsetCardDef 0 n m) :=
  ((C.submoduleFinsetCardDef 1 n m).map C.matrixLinearMapFinsetDef).comap (C.submoduleFinsetCardDef 0 n m).subtype

private abbrev auxDef_5951 (n : ℕ) (m : ℤ) : Type u :=
  C.submoduleFinsetCardDef 0 n m ⧸ C.submoduleComapDef_3 n m

variable {C} in
private lemma subsingleton_of_card_lem {m : ℤ} {p : ℕ} (hp : Fintype.card ι < p) :
    Subsingleton (C.auxDef_5951 p m) := by
  have : Subsingleton (C.submoduleFinsetCardDef 0 p m) := ⟨fun x y => Subtype.ext <| by
    rw [eq_zero_of_finset_card_lem (iff_of_finset_lem_55.1 x.2).1 hp,
      eq_zero_of_finset_card_lem (iff_of_finset_lem_55.1 y.2).1 hp]⟩
  exact (Submodule.mkQ_surjective _).subsingleton

private def aux_sym_3112 (n : ℕ) (m : ℤ) (J : {J : Finset ι // J.card = n}) :
    C.submoduleFinsetCardDef 0 n m →ₗ[B] C.submoduleFinsetFinsuppDef 0 J.1 m :=
  ((LinearMap.proj J.1).comp (C.submoduleFinsetCardDef 0 n m).subtype).codRestrict _ fun c => by
    have := Submodule.mem_pi.1 c.2 J.1 (Set.mem_univ _)
    split_ifs at this with h
    · exact this
    · exact absurd J.2 h

private def submoduleLinearMapFinsetDef_4 (n : ℕ) (m : ℤ) :
    C.submoduleFinsetCardDef 0 n m →ₗ[B] (J : {J : Finset ι // J.card = n}) → C.matrixSubmoduleFinsetDef_2 J.1 m :=
  LinearMap.pi fun J => (Submodule.mkQ _) ∘ₗ C.aux_sym_3112 n m J

private lemma aux_surjective_lem_4 (n : ℕ) (m : ℤ) : Function.Surjective (C.submoduleLinearMapFinsetDef_4 n m) := by
  classical
  intro g
  choose r hr using fun J => Submodule.mkQ_surjective _ (g J)
  have hmem : (fun K => if h : K.card = n then (r ⟨K, h⟩ : Fin (C.rank 0) → auxDef_7772 ι B)
      else 0) ∈ C.submoduleFinsetCardDef 0 n m := by
    refine Submodule.mem_pi.2 fun K _ => ?_
    dsimp only
    split_ifs with h
    · exact (r ⟨K, h⟩).2
    · exact zero_mem _
  refine ⟨⟨_, hmem⟩, funext fun J => ?_⟩
  rw [← hr J]
  simp only [submoduleLinearMapFinsetDef_4, LinearMap.pi_apply, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  simp only [aux_sym_3112, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  split_ifs with h
  · rfl
  · exact absurd J.2 h

private lemma linear_map_eq_lem_43 (n : ℕ) (m : ℤ) :
    LinearMap.ker (C.submoduleLinearMapFinsetDef_4 n m) = C.submoduleComapDef_3 n m := by
  classical
  ext ⟨c, hc⟩
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have aux_sym_5952 : ∀ J : {J : Finset ι // J.card = n}, ∃ u ∈ C.submoduleFinsetFinsuppDef 1 J.1 m,
        ((C.diff 0).map (mvpolyRingHomDef_11 ι B)).mulVec u = c J.1 := by
      intro J
      have := congrFun h J
      simp only [submoduleLinearMapFinsetDef_4, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.mem_map] at this
      exact this
    choose u hu huc using aux_sym_5952
    refine Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨fun K => if h : K.card = n then u ⟨K, h⟩ else 0, ?_, funext fun K => ?_⟩)
    · refine Submodule.mem_pi.2 fun K _ => ?_
      split_ifs with h
      · exact hu _
      · exact zero_mem _
    · rw [eq_of_finset_lem_442, matrixFinsetDef_11]
      split_ifs with h
      · exact huc ⟨K, h⟩
      · simp [eq_zero_of_finset_card_lem_2 (iff_of_finset_lem_55.1 hc).1 h]
  · intro h
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    funext J
    simp only [submoduleLinearMapFinsetDef_4, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨e J.1, ?_, ?_⟩
    · have := Submodule.mem_pi.1 he J.1 (Set.mem_univ _)
      split_ifs at this with h'
      · exact this
      · exact absurd J.2 h'
    · exact congrFun hce J.1

variable {C}

private lemma of_finset_lem_10 {m : ℤ}
    (h_step_56079 : ∀ J : Finset ι, J.Nonempty → Module.Flat B (C.matrixSubmoduleFinsetDef_2 J m)) {p : ℕ}
    (hp : 1 ≤ p) : Module.Flat B (C.auxDef_5951 p m) := by
  classical
  have (J : {J : Finset ι // J.card = p}) : Module.Flat B (C.matrixSubmoduleFinsetDef_2 J.1 m) :=
    h_step_56079 J.1 (Finset.card_pos.1 (by rw [J.2]; omega))
  exact Module.Flat.of_linearEquiv
    (((Submodule.quotEquivOfEq _ _ (C.linear_map_eq_lem_43 p m).symm).trans
      ((C.submoduleLinearMapFinsetDef_4 p m).quotKerEquivOfSurjective (C.aux_surjective_lem_4 p m))).trans
      (DirectSum.linearEquivFunOnFintype B _ _).symm)

variable (C)

variable [LinearOrder ι]

private lemma mem_of_finset_lem_29 {j n : ℕ} {m : ℤ} {c : Finset ι → Fin (C.rank j) → auxDef_7772 ι B}
    (hc : c ∈ C.submoduleFinsetCardDef j n m) : finsetCardSumDef_6 c ∈ C.submoduleFinsetCardDef j (n + 1) m := by
  rw [iff_of_finset_lem_55] at hc ⊢
  have h := aux_lem_27191 ι B _ n (C.aux_decl_169 j m) c
  exact ⟨h.1 hc.1, h.2 hc.2⟩

private def linearMapDef_96 (n : ℕ) (m : ℤ) :
    C.submoduleFinsetCardDef 0 n m →ₗ[B] C.submoduleFinsetCardDef 0 (n + 1) m :=
  (linearMapFinsetDef_6 _).restrict fun _ hc => C.mem_of_finset_lem_29 hc

private def submoduleLinearMapDef_2 (n : ℕ) (m : ℤ) : C.auxDef_5951 n m →ₗ[B] C.auxDef_5951 (n + 1) m :=
  (C.submoduleComapDef_3 n m).mapQ (C.submoduleComapDef_3 (n + 1) m) (C.linearMapDef_96 n m) fun x hx => by
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨finsetCardSumDef_6 e, C.mem_of_finset_lem_29 he, ?_⟩)
    rw [eq_of_finset_lem_442, (aux_lem_11229 ι B C 0).1, ← eq_of_finset_lem_442, hce]
    rfl

variable {C}

private lemma mem_of_finset_lem_76 {m : ℤ} (h₀ : C.finsetDef_41 0 0 m)
    {c : Finset ι → Fin (C.rank 0) → auxDef_7772 ι B} (hc : c ∈ C.submoduleFinsetCardDef 0 0 m)
    {e : Finset ι → Fin (C.rank 1) → auxDef_7772 ι B} (he : AuxNs3712 1 e)
    (hce : finsetCardSumDef_6 c = C.matrixFinsetDef_11 0 e) : c ∈ (C.submoduleFinsetCardDef 1 0 m).map C.matrixLinearMapFinsetDef := by
  rw [iff_of_finset_lem_55] at hc
  obtain ⟨b, f, -, -, hf, hfh, h_step_52620⟩ := h₀ c e hc.1 hc.2 he hce
  refine Submodule.mem_map.2 ⟨f, iff_of_finset_lem_55.2 ⟨hf, hfh⟩, funext fun J => ?_⟩
  rcases eq_or_ne J ∅ with rfl | aux_sym_5952
  · rw [h_step_52620]
    simp [finsetCardSumDef_6, eq_of_finset_lem_442]
  · have hJ' : J.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 aux_sym_5952)
    rw [eq_of_finset_lem_442, eq_zero_of_finset_card_lem_2 hc.1 hJ']
    simp [matrixFinsetDef_11, eq_zero_of_finset_card_lem_2 hf hJ']

private lemma aux_injective_lem_30 {m : ℤ} (h₀ : C.finsetDef_41 0 0 m) :
    Function.Injective (C.submoduleLinearMapDef_2 0 m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, submoduleLinearMapDef_2, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_comap.2
    (mem_of_finset_lem_76 h₀ hc (iff_of_finset_lem_55.1 he).1 hce.symm)

private lemma linear_map_eq_of_card_lem {m : ℤ} (hex : ∀ n ≤ Fintype.card ι, C.finsetDef_41 0 n m)
    (p : ℕ) : LinearMap.range (C.submoduleLinearMapDef_2 p m) = LinearMap.ker (C.submoduleLinearMapDef_2 (p + 1) m) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    simp only [LinearMap.mem_ker, Submodule.mkQ_apply, submoduleLinearMapDef_2, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h : C.linearMapDef_96 (p + 1) m (C.linearMapDef_96 p m ⟨c, hc⟩) = 0 :=
      Subtype.ext (aux_lem_5403 ι _ c)
    rw [h]
    exact zero_mem _
  · intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, submoduleLinearMapDef_2, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    have hc' := iff_of_finset_lem_55.1 hc
    by_cases hp : p + 1 ≤ Fintype.card ι
    · obtain ⟨b, f, hb, h_step_29025, hf, hfh, h_step_52620⟩ :=
        hex (p + 1) hp c e hc'.1 hc'.2 (iff_of_finset_lem_55.1 he).1 hce.symm
      refine ⟨Submodule.Quotient.mk ⟨b, iff_of_finset_lem_55.2 ⟨hb, h_step_29025⟩⟩, ?_⟩
      rw [submoduleLinearMapDef_2, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine Submodule.mem_comap.2 (Submodule.mem_map.2
        ⟨-f, neg_mem (iff_of_finset_lem_55.2 ⟨hf, hfh⟩), ?_⟩)
      change C.matrixLinearMapFinsetDef (-f) = finsetCardSumDef_6 b - c
      rw [map_neg, eq_of_finset_lem_442, h_step_52620]
      abel
    · obtain rfl : c = 0 := eq_zero_of_finset_card_lem hc'.1 (by omega)
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact zero_mem _


variable (C) in
private def submoduleLinearMapFinsetDef_2 (m : ℤ) : C.aux_sym_2433 0 m →ₗ[B] C.submoduleFinsetCardDef 0 0 m :=
  (LinearMap.single B (fun _ : Finset ι => Fin (C.rank 0) → auxDef_7772 ι B) ∅ ∘ₗ
    mvpolyLinearMapDef_2 _ ∘ₗ (C.aux_sym_2433 0 m).subtype).codRestrict _ fun v => by
    refine iff_of_finset_lem_55.2 ⟨⟨fun J aux_sym_5952 => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;>
      rcases eq_or_ne J ∅ with rfl | hJ'
    · rfl
    · simp [hJ'] at aux_sym_5952
    · simpa [eq_of_mvpoly_lem_142] using of_mvpoly_finset_lem_16 ∅ (v.1 l)
    · simpa [hJ'] using of_finset_lem_228 J
    · simpa [eq_of_mvpoly_lem_142, AuxNs5437.aux_decl_169] using
        (iff_of_mvpoly_lem_14 _ _).2 (Submodule.mem_pi.1 v.2 l (Set.mem_univ _))
    · simpa [hJ'] using aux_lem_17718 _

private lemma finset_lem_61 {m : ℤ} (v : C.aux_sym_2433 0 m) :
    (C.submoduleLinearMapFinsetDef_2 m v : Finset ι → Fin (C.rank 0) → auxDef_7772 ι B) =
      Pi.single ∅ fun l => mvpolyRingHomDef_11 ι B (v.1 l) :=
  rfl

variable (C) in
private def linearMapDef_46 (m : ℤ) : C.aux_sym_2433 0 m →ₗ[B] C.auxDef_5951 0 m :=
  (C.submoduleComapDef_3 0 m).mkQ ∘ₗ C.submoduleLinearMapFinsetDef_2 m

private lemma aux_surjective_lem_76 {m : ℤ} :
    Function.Surjective (C.linearMapDef_46 m) := by
  intro x
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  have hc' := iff_of_finset_lem_55.1 hc
  choose p hp using fun l => aux_eq_lem_5526 (hc'.1.aux_sym_7447 ∅ l)
  have aux_sym_6589 : p ∈ C.aux_sym_2433 0 m := Submodule.mem_pi.2 fun l _ =>
    (iff_of_mvpoly_lem_14 _ _).1 (by rw [hp]; exact hc'.2 ∅ l)
  refine ⟨⟨p, aux_sym_6589⟩, ?_⟩
  change (C.submoduleComapDef_3 0 m).mkQ (C.submoduleLinearMapFinsetDef_2 m ⟨p, aux_sym_6589⟩) = _
  congr 1
  apply Subtype.ext
  funext J
  rw [finset_lem_61]
  rcases eq_or_ne J ∅ with rfl | aux_sym_5952
  · rw [Pi.single_eq_same]
    exact funext hp
  · rw [Pi.single_eq_of_ne aux_sym_5952]
    exact (eq_zero_of_finset_card_lem_2 hc'.1
      (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 aux_sym_5952))).symm

private lemma matrix_linear_map_lem {m : ℤ} (h₀ : C.finsetDef_41 0 0 m) :
    LinearMap.ker (C.linearMapDef_46 m) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.aux_sym_2433 0 m).subtype := by
  ext v
  rw [LinearMap.mem_ker, linearMapDef_46, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, submoduleComapDef_3, Submodule.mem_comap, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨f, hf, hfv⟩ := Submodule.mem_map.1 h
    have hf' := iff_of_finset_lem_55.1 hf
    choose u hu using fun l => aux_eq_lem_5526 (hf'.1.aux_sym_7447 ∅ l)
    have hfu : f ∅ = fun l => mvpolyRingHomDef_11 ι B (u l) := funext fun l => (hu l).symm
    refine ⟨u, funext fun k => aux_injective_lem_260 ?_⟩
    have := congrFun (congrFun hfv ∅) k
    rw [finset_lem_61, Pi.single_eq_same, eq_of_finset_lem_442, matrixFinsetDef_11, hfu] at this
    rw [← this]
    simp [RingHom.map_mulVec, Function.comp_def]
  · rintro ⟨u, hu⟩
    refine mem_of_finset_lem_76 h₀ (C.submoduleLinearMapFinsetDef_2 m v).2
      (e := fun J => if J.card = 1 then fun l => mvpolyRingHomDef_11 ι B (u l) else 0)
      ⟨fun J aux_sym_5952 => ?_, fun J l => ?_⟩ ?_
    · by_contra h
      simp [h] at aux_sym_5952
    · split_ifs
      · exact of_mvpoly_finset_lem_16 J (u l)
      · exact of_finset_lem_228 J
    · funext J
      rw [finset_lem_61, card_eq_of_finset_lem_2, matrixFinsetDef_11]
      split_ifs
      · funext k
        rw [← hu]
        simp [RingHom.map_mulVec, Function.comp_def]
      · simp

private def submoduleLinearMapDef_3 {m : ℤ} (h₀ : C.finsetDef_41 0 0 m) : C.aux_sym_6678 m ≃ₗ[B] C.auxDef_5951 0 m :=
  (Submodule.quotEquivOfEq _ _ (matrix_linear_map_lem h₀).symm).trans
    ((C.linearMapDef_46 m).quotKerEquivOfSurjective aux_surjective_lem_76)

end AuxNs5437

theorem aux_lem_17087 : auxDef_10165 := by
  intro aux_sym_10493 ι B _ _ _ _ C m hex h_step_56079
  have h₀ := hex 0 (Nat.zero_le _)
  have : Module.Flat B (C.auxDef_5951 0 m) :=
    aux_sym_10493 B (fun p => C.auxDef_5951 p m) (fun p => C.submoduleLinearMapDef_2 p m) (Fintype.card ι)
      (aux_injective_lem_30 h₀) (linear_map_eq_of_card_lem hex)
      (fun _ hp => subsingleton_of_card_lem hp) (fun _ hp => of_finset_lem_10 h_step_56079 hp)
  exact Module.Flat.of_linearEquiv (submoduleLinearMapDef_3 h₀)

end aux_sym_5167.aux_sym_6953.AuxNs41


