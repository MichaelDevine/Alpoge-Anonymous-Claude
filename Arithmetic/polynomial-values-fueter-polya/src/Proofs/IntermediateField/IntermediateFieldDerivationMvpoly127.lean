module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial
open Fintype (card)

namespace AuxNs6691

section AuxNs6858

variable {σ τ : Type}

theorem aux_sym_6714 {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem aux_sym_10023 {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem aux_sym_10705 {K : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K} {x : K}
    (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, aux_sym_6714 hg hb, hx⟩

theorem aux_lem_15362 {K : Type} [CommRing K] {g : ℕ} {y : τ → K} {x : K} (e : σ ≃ τ)
    (h : aux_sym_9536 g y x) : aux_sym_9536 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  refine ⟨rename (Option.map e.symm) H, ?_, aux_sym_10023 (Option.map_injective e.symm.injective) hb, ?_⟩
  · exact (rename_injective _ (Option.map_injective e.symm.injective)).ne_iff' (map_zero _) |>.mpr hH
  · have hcomp : (fun o : Option σ => o.elim x (y ∘ e)) ∘ Option.map e.symm = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hcomp]
    exact hx

theorem aux_sym_6781 {K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (h : aux_sym_9536 g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  obtain ⟨H, hH, -, aux_sym_6647⟩ := h
  have hind := (hy.option_iff_transcendental x).mpr hx
  apply hH
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  apply hind
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact aux_sym_6647

end AuxNs6858

section DerivationMvpolyNs25

variable {σ τ R : Type} [CommRing R]

theorem mvpoly_eq_lem_10 {f : σ → τ} (hf : Function.Injective f) (k : σ) (p : MvPolynomial σ R) :
    pderiv (f k) (rename f p) = rename f (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply, hf.eq_iff]
    split_ifs <;> simp

theorem mvpoly_eq_zero_lem_64 {f : σ → τ} {l : τ} (hl : ∀ k, f k ≠ l) (p : MvPolynomial σ R) :
    pderiv l (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, (hl i).symm]

theorem mvpoly_sum_eq_lem_22 {F : Type} [Field F] [Fintype σ] [Fintype τ] {f : σ → τ} (hf : Function.Injective f)
    (u z : τ → F) (P : MvPolynomial σ ℤ) :
    ∑ l, u l * aeval z (pderiv l (rename f P)) = ∑ k, u (f k) * aeval (z ∘ f) (pderiv k P) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun l _ hl => ?_,
    Finset.sum_image fun a _ b _ hab => hf hab]
  · simp [mvpoly_eq_lem_10 hf, aeval_rename]
  · rw [mvpoly_eq_zero_lem_64 fun k hk => hl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩), map_zero, mul_zero]

variable {γ F : Type} [Field F]

theorem aeval_of_mvpoly_lem_41 (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) = aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, aeval_X, hp, Sum.elim_inl, Sum.elim_inr, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem mvpoly_aeval_lem_39 (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl j => simp [Derivation.leibniz, hp]
    | inr s =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply,
        Sum.inr.injEq, map_add]
      split_ifs <;> simp

end DerivationMvpolyNs25

section AuxNs4045

variable {σ : Type} (S : AuxNs343 σ) (ν : Type)

def aux_sym_8327 : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

theorem aux_injective_lem_340 : Function.Injective (aux_sym_8327 S ν) := by
  rintro (a | a) (b | b) h <;> simp_all [aux_sym_8327]

theorem aux_eq_lem_3586 {K : Type} (c : S.γ → K) (x : σ ⊕ ν → K) :
    Sum.elim c x ∘ aux_sym_8327 S ν = Sum.elim c (x ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

def finsetDef_318 : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

variable {ν}

def mvpolyDef_98 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ
  | .inl j => rename Sum.inl (S.H j)
  | .inr (.inl s) => rename (aux_sym_8327 S ν) (S.R s)
  | .inr (.inr n) => rename Sum.inr (ρ n)

variable {S}

theorem of_mvpoly_lem_12 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, aux_sym_388 g (ρ i)) (hS : S.AuxNs32 g) :
    ∀ i, aux_sym_388 g (mvpolyDef_98 S ρ i)
  | .inl j => aux_sym_10023 Sum.inl_injective (hS.2.1 j)
  | .inr (.inl s) => aux_sym_10023 (aux_injective_lem_340 S ν) (hS.2.2 s)
  | .inr (.inr n) => aux_sym_10023 Sum.inr_injective (hρ n)

theorem of_mvpoly_lem_380 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {F : Type} [Field F]
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {c : S.γ → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hx : AuxNs332 ρ x v) (hS : S.aux_sym_6738 c (x ∘ Sum.inl)) :
    mvpolyFinsetAevalDef_14 (finsetDef_318 S ν) (mvpolyDef_98 S ρ) (Sum.elim c x) := by
  refine ⟨?_, fun u hu aux_sym_8385 => ?_⟩
  · rintro (j | s | n) hi
    · simpa [mvpolyDef_98, aeval_rename] using hS.1.1 j (by simpa [finsetDef_318] using hi)
    · rw [mvpolyDef_98, aeval_rename, aux_eq_lem_3586, ← aeval_of_mvpoly_lem_41]
      exact hS.2.1 s (by simpa [finsetDef_318] using hi)
    · simpa [mvpolyDef_98, aeval_rename] using hx.1 n
  have h1 : ∀ j, u (.inl j) = 0 := by
    have := hS.1.2 (u ∘ Sum.inl) (fun j hj => hu _ (by simp [finsetDef_318, hj])) fun j hj => by
      have h := aux_sym_8385 (.inl j) (by simp [finsetDef_318, hj])
      rw [mvpolyDef_98, mvpoly_sum_eq_lem_22 Sum.inl_injective] at h
      simpa using h
    exact fun j => congrFun this j
  have h2 : ∀ s, u (.inr (.inl s)) = 0 := by
    have := hS.2.2 (fun s => u (.inr (.inl s))) (fun s hs => hu _ (by simp [finsetDef_318, hs])) fun s hs => by
      have h := aux_sym_8385 (.inr (.inl s)) (by simp [finsetDef_318, hs])
      rw [mvpolyDef_98, mvpoly_sum_eq_lem_22 (aux_injective_lem_340 S ν), aux_eq_lem_3586, Fintype.sum_sum_type] at h
      simpa [aux_sym_8327, h1, mvpoly_aeval_lem_39, aeval_of_mvpoly_lem_41] using h
    exact fun s => congrFun this s
  have h3 : ∀ n, u (.inr (.inr n)) = 0 := by
    have := Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (v := fun n => u (.inr (.inr n))) (funext fun n => by
      have h := aux_sym_8385 (.inr (.inr n)) (by simp [finsetDef_318])
      rw [mvpolyDef_98, mvpoly_sum_eq_lem_22 Sum.inr_injective, Fintype.sum_sum_type] at h
      simpa [Matrix.mulVec, dotProduct, h2, mul_comm] using h)
    exact fun n => congrFun this n
  funext i
  rcases i with j | s | n
  exacts [h1 j, h2 s, h3 n]

end AuxNs4045

section Bounds

variable {G G' : ℕ → ℕ}

theorem aux_le_lem_6144 (hG : aux_sym_8606 G) (b : ℕ) : 5 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 5 * b ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun b => (by omega : b ≤ 5 * b).trans (aux_le_lem_6144 hG b)) k _

theorem aux_le_lem_743 (h : Lift G G') (g : ℕ) : 5 * g ≤ G' g :=
  (aux_le_lem_6144 h.1 g).trans ((aux_le_lem_5421 h.1 (by norm_num : 1 ≤ 99) g).trans (h.2 g))

theorem aux_le_lem_8898 (h : Lift G G') (g : ℕ) : G (2 * g) ≤ G' g := by
  have h2 : G (2 * g) ≤ G^[2] g :=
    h.1.1 ((by omega : 2 * g ≤ 5 * g).trans (aux_le_lem_6144 h.1 g))
  exact h2.trans ((aux_le_lem_5421 h.1 (by norm_num : 2 ≤ 99) g).trans (h.2 g))

end Bounds

section AuxNs4317

variable {σ : Type} (S : AuxNs343 σ) (ν : Type)

def auxDef_11058 : S.U ⊕ S.T ≃ finsetDef_318 S ν :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨.inl j.1, by simp [finsetDef_318]⟩) fun s => ⟨.inr (.inl s.1), by simp [finsetDef_318]⟩)
    ⟨by rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;> simp_all [Subtype.ext_iff], by
      rintro ⟨j | s | n, h⟩
      · exact ⟨.inl ⟨j, by simpa [finsetDef_318] using h⟩, rfl⟩
      · exact ⟨.inr ⟨s, by simpa [finsetDef_318] using h⟩, rfl⟩
      · simp [finsetDef_318] at h⟩

theorem aux_eq_lem_6449 {K : Type} (w : S.γ ⊕ (σ ⊕ ν) → K) :
    (fun t : finsetDef_318 S ν => w t) ∘ auxDef_11058 S ν = S.aux_decl_202 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

end AuxNs4317

section Basis

variable {K α β γ ι : Type} [Field K] [CharZero K]

theorem aux_lem_9076 [Finite ι] (a : α → K) (b : β → K) (c : γ → K) (w : ι → K)
    (hind : AlgebraicIndependent ℚ (Sum.elim a b)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j)) (hw : gen w = ⊤)
    (hK : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))) (w l)) :
    IsTranscendenceBasis (gen c) b := by
  set aux_sym_6518 := IntermediateField.adjoin ℚ (Set.range a)
  have hswap : Sum.elim a b ∘ Sum.swap = Sum.elim b a := by
    funext z
    cases z <;> rfl
  have hb₀ : AlgebraicIndependent aux_sym_6518 b := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp (hswap ▸ hind.comp Sum.swap (Function.LeftInverse.injective Sum.swap_swap))).2
  have hle : aux_sym_6518 ≤ gen c := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  let _ : Algebra aux_sym_6518 (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower aux_sym_6518 (gen c) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic aux_sym_6518 (gen c) := ⟨fun z => by
    have aux_sym_446 : gen c ≤ (algebraicClosure aux_sym_6518 K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact mem_algebraicClosure_iff.mpr (hc j))
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom aux_sym_6518 (gen c) K) Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp (aux_sym_446 z.2))⟩
  have hb : AlgebraicIndependent (gen c) b := hb₀.extendScalars (gen c)
  refine hb.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp ?_)
  set L := IntermediateField.adjoin (gen c) (Set.range b)
  set κ₁ := IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))
  have hle₁ : κ₁ ≤ L.restrictScalars ℚ := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i | i, rfl⟩
    · show a i ∈ L
      exact L.algebraMap_mem ⟨a i, ha i⟩
    · show b i ∈ L
      exact IntermediateField.subset_adjoin (gen c) (Set.range b) (Set.mem_range_self i))
  let φ : κ₁ →+* L :=
    { toFun := fun z => ⟨z, hle₁ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra κ₁ L := φ.toAlgebra
  have : IsScalarTower κ₁ L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have aux_sym_446 : gen w ≤ (algebraicClosure κ₁ K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact mem_algebraicClosure_iff.mpr (hK l))
  refine ⟨fun z => ?_⟩
  have hz : IsAlgebraic κ₁ z := mem_algebraicClosure_iff.mp (aux_sym_446 (by rw [hw]; trivial))
  have hinj : Function.Injective (algebraMap κ₁ L) := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  exact hz.extendScalars hinj

end Basis

end AuxNs6691

open AuxNs6691 in
theorem aux_lem_13489 : AuxNs6691 := by
  intro dual lift etale G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ h_step_40194 htan hat
  classical
  have h_step_31211 : AuxNs32.AuxNs454 G := hL.2.2.2.2.2.2.2.2.2.1
  have h_step_1991 := of_mvpoly_lem_380 htan hat
  obtain ⟨K, _, _, w, hgen, hspec, aux_sym_6647, hind⟩ :=
    lift (S.γ ⊕ (σ ⊕ ν)) F (finsetDef_318 S ν) (mvpolyDef_98 S ρ) (Sum.elim c x) h_step_1991
  have h_step_577 : mvpolyFinsetAevalDef_14 (finsetDef_318 S ν) (mvpolyDef_98 S ρ) w :=
    etale _ K F (finsetDef_318 S ν) (mvpolyDef_98 S ρ) w (Sum.elim c x) hspec aux_sym_6647 h_step_1991
  have h_step_31574 : AlgebraicIndependent ℚ (S.aux_decl_202 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) := by
    rw [← aux_eq_lem_6449]
    exact hind.comp _ (auxDef_11058 S ν).injective
  have h_step_18668 : card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
    rw [Fintype.card_sum]
    have := h_step_40194.1
    omega
  have hsize : ∀ l, aux_sym_9536 (G' g) (S.aux_decl_202 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) (w l) := fun l => by
    have h := h_step_31211 (2 * g) _ K (finsetDef_318 S ν) (mvpolyDef_98 S ρ) w h_step_18668
      (fun i _ => aux_sym_6714 (by omega) (of_mvpoly_lem_12 hρ h_step_40194 i)) h_step_577 l
    have h' := aux_lem_15362 (auxDef_11058 S ν) h
    rw [aux_eq_lem_6449] at h'
    exact aux_sym_10705 (aux_le_lem_8898 hGG' g) h'
  have h_step_42037 : AuxNs3351 (w ∘ Sum.inl) c := fun f hf => by
    have := hspec (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have h_step_13635 : ∀ j ∉ S.U, aeval (w ∘ Sum.inl) (S.H j) = 0 := fun j hj => by
    have := aux_sym_6647 (.inl j) (by simpa [finsetDef_318] using hj)
    rwa [mvpolyDef_98, aeval_rename] at this
  have h_step_47325 : mvpolyFinsetAevalDef_14 S.U S.H (w ∘ Sum.inl) := etale S.γ K F S.U S.H (w ∘ Sum.inl) c h_step_42037 h_step_13635 hat.1
  let eT : Fin (card S.T) ≃ S.T := (Fintype.equivFin S.T).symm
  let a : S.U → K := fun j => w (.inl j)
  let b : Fin (card S.T) → K := fun i => w (.inr (.inl (eT i)))
  have hab : Sum.elim a b = S.aux_decl_202 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) ∘ Equiv.sumCongr (Equiv.refl _) eT := by
    funext z
    cases z <;> rfl
  have h_step_51727 : AlgebraicIndependent ℚ (Sum.elim a b) := by
    rw [hab]
    exact h_step_31574.comp _ (Equiv.injective _)
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl)) b := by
    refine aux_lem_9076 a b (w ∘ Sum.inl) w h_step_51727
      (fun j => IntermediateField.subset_adjoin ℚ _ ⟨j.1, rfl⟩) (fun j => ?_) hgen fun l => ?_
    · exact aux_sym_6781 (h_step_51727.comp Sum.inl Sum.inl_injective)
        (h_step_31211 g S.γ K S.U S.H (w ∘ Sum.inl) h_step_40194.1 (fun i _ => h_step_40194.2.1 i) h_step_47325 j)
    · rw [hab] at h_step_51727 ⊢
      exact aux_sym_6781 h_step_51727 (aux_lem_15362 _ (hsize l))
  obtain ⟨D, h_step_20501, h_step_35907⟩ := dual K (gen (w ∘ Sum.inl)) _ b hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    have htop : IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hle : gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ :=
        IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
      exact hle (by rw [hgen]; trivial)
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range w)
  let X : AuxStruct16 :=
    { K := K, κ := gen (w ∘ Sum.inl), fld_2344 := IntermediateField.fg_adjoin_of_finite (Set.finite_range _),
      fg := hfg, s := card S.T, T := b, basis := hbasis, D := D, vertical := h_step_20501, dual := h_step_35907 }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, eT, fun i => rfl, ⟨h_step_31574, rfl, ?_, ?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hgen
  · have hU : card S.U ≤ card S.γ := by
      rw [Fintype.card_coe]
      exact S.U.card_le_univ
    have hT : card S.T ≤ card σ := by
      rw [Fintype.card_coe]
      exact S.T.card_le_univ
    have h5 := aux_le_lem_743 hGG' g
    have := h_step_40194.1
    simp only [Fintype.card_sum] at hcard ⊢
    show card S.U + card S.T + card S.γ + (card σ + card ν) + card S.T ≤ G' g
    omega
  · exact ⟨fun j => hsize _, fun l => hsize _, fun i => hsize _⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hspec
  · have := aux_sym_6647 (.inr (.inr i)) (by simp [finsetDef_318])
    rwa [mvpolyDef_98, aeval_rename] at this

end aux_sym_5167.V.aux_sym_7037.Field
