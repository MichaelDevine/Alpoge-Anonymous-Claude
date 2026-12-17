module
public import Proofs.Polynomial.PolyRingHomFinset8
public import Proofs.NumberField.NumberFieldPolySubmodule2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs5
public import Proofs.IntermediateField.IntermediateFieldPolyMatrix10

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

abbrev auxDef_3974 (g : ℕ) : ℕ := 8 * (8 * g - 8) ^ 4

abbrev aux_sym_6503 (g d : ℕ) : Type := Fin 3 → Fin (aux_sym_8316 g d) → Fin (auxDef_3974 g + 1)

def aux_sym_2482.polyAlgHomAevalDef_19 {g d : ℕ} (X : aux_sym_2482 g d) (e : Fin (aux_sym_8316 g d) → X.K) {l : HeightOneSpectrum (𝓞 X.F)}
    (r : AuxNs4701 X.K X.aux_sym_354 X.L l) (la la' : aux_sym_6503 g d) : Prop :=
  ∃ (e' : Fin (aux_sym_8316 g d) → r.fld_1608) (G G' : r.aux_sym_1599[X][Y]),
    (∀ a, e' a = r.reduction.aux_sym_269 (algebraMap X.K X.L (e a / aux_sym_1376 X.F X.x r.coord ^ 4))) ∧
    AuxNs5568 (((4 : ℕ) : ℤ) • aux_sym_10661 r.aux_sym_1599 (r.reduction.aux_sym_269 (algebraMap X.K X.L r.coord)))
      (auxDef_11738 e' la) G ∧
    AuxNs5568 (((4 : ℕ) : ℤ) • aux_sym_10661 r.aux_sym_1599 (r.reduction.aux_sym_269 (algebraMap X.K X.L r.coord)))
      (auxDef_11738 e' la') G' ∧
    ∀ P : aux_sym_360 r.aux_sym_1599 r.fld_1608,
      (P.1 (auxDef_2065 (auxDef_11738 e' la)) ≤ 1 ∧ P.1 (aeval (auxDef_2065 (auxDef_11738 e' la)) (polyDef_142 (8 * g - 8) G)) = 1) ∨
        AuxNs6688 (auxDef_2065 (auxDef_11738 e' la')) (auxDef_13601 (auxDef_11738 e' la')) G' P

variable {s : AuxNs1294} {d : ℕ}

structure AuxNs3311 (la : s.σ.Γ → aux_sym_6503 s.σ.g d) (X : aux_sym_2482 s.σ.g d) (e : Fin (aux_sym_8316 s.σ.g d) → X.K) where
  G : s.σ.Γ → X.F[X][Y]
  π : X.F[X]
  a : Fin s.β.r → X.F
  pair : HeightOneSpectrum (𝓞 X.F) → s.σ.Γ × s.σ.Γ
  aux_sym_4741 : ∀ c, X.AuxNs6201 e (la c) (G c)
  covers : X.AuxNs295 e (la (s.σ.base 0)) (la (s.σ.base 1)) (G (s.σ.base 0)) (G (s.σ.base 1))
  simple : ∀ P : aux_sym_360 X.aux_sym_354 X.L,
    P.aux_sym_61 (algebraMap X.K X.L (auxDef_11738 e (la s.σ.aux_decl_918) 0)) + X.aux_sym_7840 P ≤ 1
  monic : AuxNs5820 s.β.d π
  two_le : 2 ≤ s.β.r
  injective : Function.Injective a
  branch : ∀ t : X.L, t = algebraMap X.K X.L (aeval (auxDef_2065 (auxDef_11738 e (la s.σ.aux_decl_918))) π) →
    ∀ P : aux_sym_360 X.aux_sym_354 X.L, P.1 (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e (la s.σ.aux_decl_918)))) ≤ 1 →
      (∀ i, P.ev t ≠ algebraMap X.F X.aux_sym_354 (a i)) → P.aux_sym_61 (t - algebraMap X.aux_sym_354 X.L (P.ev t)) = 1
  aux_sym_3124 : ∀ l (hl : l ∉ X.S), X.polyAlgHomAevalDef_19 e (X.place l hl) (la (pair l).1) (la (pair l).2)

private theorem aux_sym_2482.aux_eq_lem_10289 {g d : ℕ} (X : aux_sym_2482 g d) {T : X.K} (hT : Transcendental X.F T) :
    aux_sym_1376 X.F T X.x * aux_sym_1376 X.F X.x T = 1 := by
  apply (algebraMap X.K X.L).injective
  have hTs := alg_hom_lem_174 X.aux_sym_354 X.L hT
  have h := aux_eq_lem_9095 hTs (alg_hom_lem_174 X.aux_sym_354 X.L X.transcendental) (algebraMap X.K X.L T)
  rw [aux_eq_lem_14274 hTs] at h
  rw [map_mul, map_one, alg_hom_eq_lem_232 X.aux_sym_354 X.L hT, alg_hom_eq_lem_232 X.aux_sym_354 X.L X.transcendental]
  exact h.symm

private theorem aux_ne_zero_lem_735 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (r : aux_sym_5642 ι → F)
    (v : auxDef_58 ι) : polyDef_109 r v ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  unfold AuxNs150.polyFinsetDef_3
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    have h0 := congrArg (fun p => coeff p 0) h
    simp at h0

def AuxNs1294.aux_decl_836 (s : AuxNs1294) : ℕ := s.σ.auxDef_1669 ^ 2 + s.β.r

def AuxNs1294.aux_sym_4591 (s : AuxNs1294) : ℕ :=
  Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911 * ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836)

namespace AuxNs3311

variable {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d} {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e)

abbrev aux_sym_10431 (_C : AuxNs3311 la X e) (c : s.σ.Γ) : X.K := auxDef_2065 (auxDef_11738 e (la c))

abbrev aux_sym_2797 (_C : AuxNs3311 la X e) (c : s.σ.Γ) : X.K := auxDef_13601 (auxDef_11738 e (la c))

abbrev aux_sym_382 (c : s.σ.Γ) : X.K := aevalAeval (C.aux_sym_10431 c) (C.aux_sym_2797 c) (derivative (C.G c))

def auxDef_5747 : s.auxDef_1933 → X.K
  | .inl c => C.aux_sym_10431 c
  | .inr v => (aeval (C.aux_sym_10431 s.σ.aux_decl_918) C.π - algebraMap X.F X.K (C.a v.1.2.1)) /
      algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1)

def auxDef_12983 : s.auxDef_1933 → X.K
  | .inl c => C.aux_sym_382 c ^ s.σ.auxDef_1669
  | .inr v => aeval (C.auxDef_5747 (.inr v)) (polyDef_109 (AuxNs150.auxDef_3910 C.a) v)

private theorem aux_lt_lem_714 : 0 < s.σ.auxDef_1669 := by
  have := s.σ.two_le
  unfold AuxNs38.auxDef_1669
  omega

private theorem aux_lem_17995 (c : s.σ.Γ) : AuxNs5820 s.σ.auxDef_1669 (C.G c) := by
  have e : (C.G c).natDegree = s.σ.auxDef_1669 := (C.aux_sym_4741 c).poly_eq_lem_2 s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.aux_sym_4741 c).aux_lem_11925.monic.coeff_natDegree

private theorem alg_hom_ne_zero_lem_25 (v : auxDef_58 (Fin s.β.r)) :
    algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1) ≠ 0 :=
  (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne v.2.1.symm))

private theorem poly_aeval_lem_12 (v : auxDef_58 (Fin s.β.r)) : aeval (C.aux_sym_10431 s.σ.aux_decl_918) C.π =
    aeval (C.auxDef_5747 (.inr v)) (Polynomial.C (C.a v.1.2.2 - C.a v.1.2.1) * Polynomial.X + Polynomial.C (C.a v.1.2.1)) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  simp only [auxDef_5747]
  rw [mul_div_cancel₀ _ (C.alg_hom_ne_zero_lem_25 v), sub_add_cancel]

private theorem aeval_eq_lem_14 (v : auxDef_58 (Fin s.β.r)) :
    X.F⟮C.auxDef_5747 (.inr v)⟯ = X.F⟮aeval (C.aux_sym_10431 s.σ.aux_decl_918) C.π⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · simp only [auxDef_5747]
    exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  · rw [C.poly_aeval_lem_12 v, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _)

theorem aux_lem_16085 (η : s.auxDef_1933) : Transcendental X.F (C.auxDef_5747 η) := by
  cases η with
  | inl c => exact (C.aux_sym_4741 c).aux_lem_11925.transcendental
  | inr v =>
    have H := (C.aux_sym_4741 s.σ.aux_decl_918).aux_lem_11925.aeval_lem_62 s.β.d_pos C.monic
    rw [C.poly_aeval_lem_12 v] at H
    exact (transcendental_aeval_iff.1 H).1

theorem finrank_eq_lem_73 (η : s.auxDef_1933) : finrank X.F⟮C.auxDef_5747 η⟯ X.K = s.σ.auxDef_1669 * s.auxDef_922 η := by
  cases η with
  | inl c =>
    change finrank X.F⟮C.aux_sym_10431 c⟯ X.K = s.σ.auxDef_1669 * 1
    rw [mul_one, ← (C.aux_sym_4741 c).aux_lem_11925.natDegree_eq]
    exact (C.aux_sym_4741 c).poly_eq_lem_2 s.σ.two_le
  | inr v =>
    change finrank X.F⟮C.auxDef_5747 (.inr v)⟯ X.K = s.σ.auxDef_1669 * s.β.d
    rw [C.aeval_eq_lem_14 v]
    exact (C.aux_sym_4741 s.σ.aux_decl_918).aux_lem_11925.finrank_aeval_eq_lem_2 (C.aux_lem_17995 _) aux_lt_lem_714 s.β.d_pos C.monic

theorem aux_lem_24563 (η : s.auxDef_1933) : FiniteDimensional X.F⟮C.auxDef_5747 η⟯ X.K := by
  have hd : 0 < s.auxDef_922 η := by cases η <;> simp [AuxNs1294.auxDef_922, s.β.d_pos]
  exact Module.finite_of_finrank_pos (by rw [C.finrank_eq_lem_73]; exact Nat.mul_pos aux_lt_lem_714 hd)

theorem aux_ne_zero_lem_1174 (η : s.auxDef_1933) : C.auxDef_12983 η ≠ 0 := by
  cases η with
  | inl c => exact pow_ne_zero _ (C.aux_sym_4741 c).aux_sym_356.2.1
  | inr v => exact fun h => C.aux_lem_16085 (.inr v) ⟨_, aux_ne_zero_lem_735 _ v, h⟩

theorem aux_ne_zero_lem_1107 (η : s.auxDef_1933) :
    aux_sym_1376 X.F (C.auxDef_5747 η) X.x ≠ 0 ∧ aux_sym_1376 X.F (C.auxDef_5747 η) X.x * aux_sym_1376 X.F X.x (C.auxDef_5747 η) = 1 := by
  have h := X.aux_eq_lem_10289 (C.aux_lem_16085 η)
  exact ⟨left_ne_zero_of_mul_eq_one h, h⟩

def aux_sym_288 (η : s.auxDef_1933) : Frame X.F X.K where
  T := C.auxDef_5747 η
  μ := C.auxDef_12983 η * aux_sym_1376 X.F (C.auxDef_5747 η) X.x
  transcendental := C.aux_lem_16085 η
  finite := C.aux_lem_24563 η
  fld_1693 := mul_ne_zero (C.aux_ne_zero_lem_1174 η) (C.aux_ne_zero_lem_1107 η).1

def placeDef_8 (l : HeightOneSpectrum (𝓞 X.F)) : Set (aux_sym_5642 (Fin s.β.r)) :=
  AuxNs150.auxDef_4990 (FinitePlace.mk l).1 C.a 1

def placeCardDef (v : InfinitePlace X.F) : Set (aux_sym_5642 (Fin s.β.r)) :=
  AuxNs150.auxDef_4990 v.1 C.a (Fintype.card (Fin s.β.r) + 1)

def auxDef_6876 (Q : Set (aux_sym_5642 (Fin s.β.r))) : Set s.auxDef_1933 := Sum.inr '' {v | auxDef_4903 Q v}

theorem finset_lem_66 (hT : AuxStruct81) (l : HeightOneSpectrum (𝓞 X.F)) (i : Fin s.β.r) :
    AuxNs150.AuxNs5212 (C.placeDef_8 l) Finset.univ i := by
  have hna : IsNonarchimedean (FinitePlace.mk l).1 := fun x y => by
    simpa [FinitePlace.coe_apply] using (FinitePlace.mk l).add_le x y
  exact hT.fld_1243 (Fin s.β.r) X.F _ C.a C.injective hna i

theorem finset_of_place_lem (hT : AuxStruct81) (v : InfinitePlace X.F) (i : Fin s.β.r) :
    AuxNs150.AuxNs5212 (C.placeCardDef v) Finset.univ i :=
  hT.fld_2588 (Fin s.β.r) X.F v.1 C.a C.injective i

open Classical in
def aux_sym_2690 (hT : AuxStruct81) : AuxNs6782 X.F X.K s.auxDef_1933 where
  frame := C.aux_sym_288
  fld_2796 l := if l ∈ X.S then auxDef_6876 (C.placeDef_8 l) else {.inl (C.pair l).1}
  place_fld_2 v := auxDef_6876 (C.placeCardDef v)
  fld_2265 l := by
    split_ifs
    · obtain ⟨v, aux_sym_6589⟩ := exists_of_finset_card_lem (C.finset_lem_66 hT l ⟨0, by have := C.two_le; omega⟩)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
      exact ⟨_, v, aux_sym_6589, rfl⟩
    · exact Set.singleton_nonempty _
  fld_2516 v := by
    obtain ⟨w, hw⟩ := exists_of_finset_card_lem (C.finset_of_place_lem hT v ⟨0, by have := C.two_le; omega⟩)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
    exact ⟨_, w, hw, rfl⟩

def aux_decl_524 (f : auxDef_13761 s.σ.g → X.K) (η : s.auxDef_1933) : auxDef_12251 s.σ.g → X.K
  | .inl i => (C.aux_sym_288 η).triv i.1.1 (f i)
  | .inr true => C.auxDef_12983 η
  | .inr false => C.aux_sym_2797 (s.auxDef_10157 η)

structure AuxNs1843 (f : auxDef_13761 s.σ.g → X.K) (b : AuxNs1848 s X.F) : Prop where
  aux_sym_4513 : b.AuxNs5487
  aux_sym_4716 : ∀ c, b.aux_sym_4716 c = C.G c
  poly : AuxNs4401.polyCoeffSumDef_2 b.branch = C.π
  value : b.aux_sym_42 = C.a
  aux_sym_1845 : ∀ c i, aevalAeval (C.aux_sym_10431 c) (C.aux_sym_2797 c) (b.aux_sym_1845 c (s.basis i)) * aux_sym_1376 X.F X.x (C.aux_sym_10431 c) ^ i.1.1 =
    f i * C.aux_sym_382 c ^ (i.1.1 * s.σ.auxDef_1669)
  aux_sym_7565 : ∃ t : X.F, t ≠ 0 ∧ ∀ c c' j,
    aevalAeval (C.aux_sym_10431 c) (C.aux_sym_2797 c) (b.aux_sym_1845 c (s.σ.s c' j)) * aux_sym_1376 X.F X.x (C.aux_sym_10431 c) ^ 4 =
      t • auxDef_11738 e (la c') j * C.aux_sym_382 c ^ (4 * s.σ.auxDef_1669)

end AuxNs3311

end aux_sym_5167.aux_sym_3096
