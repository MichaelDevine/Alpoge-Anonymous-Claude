import Mathlib.Data.Rat.Star
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq11
import Proofs.Measure.MeasureIntermediateFieldNumberField9
import Proofs.Matrix.MatrixDetFinrankMem2
import Proofs.Matrix.MatrixComplexFinsetEq11
import Proofs.NumberField.NumberFieldMatrixDet27

section

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediateFieldDef_80} [NumberField M] {E : ℚ →
    auxDef_6726} {θ : auxDef_12653 n → auxDef_6726}
  {Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)} {e : auxDef_6726 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (auxDef_12653 n)} {R : Finset (auxDef_12653 n)} {F : auxDef_5114 n → ℂ}

theorem aux_iff_lem_480 (t : ℚ) : complexExpDef_7 (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [complexExpDef_7, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def linearMapDef_89 (n : Type) [Fintype n] : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ auxDef_2073 (fun _ _ _ => by simp [auxDef_2073]; ring) (fun _ _ _ => by
    simp [auxDef_2073]; ring)
    (fun _ _ _ => by simp [auxDef_2073]; ring) (fun _ _ _ => by simp [auxDef_2073]; ring)

omit [DecidableEq n] in
theorem aux_eq_lem_7429 (a b : auxDef_12653 n) : auxDef_2073 a b = linearMapDef_89 n a b := rfl

theorem aux_mem_lem_724 {a : auxDef_12653 n} (h : ∀ b ∈ auxDef_6338 n,
    ∃ z : ℤ, auxDef_2073 a b = z) : a ∈ auxDef_6338 n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine aux_iff_lem_500.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [auxDef_2073] using h (0, Pi.single i 1) (aux_iff_lem_500.2 ⟨fun _ =>
      ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ :=
      h (Pi.single i 1, 0) (aux_iff_lem_500.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [auxDef_2073, neg_eq_iff_eq_neg] using hz⟩

end aux_sym_4781.AuxNs5210

end

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediateFieldDef_80} [NumberField M] {E : ℚ →
    auxDef_6726} {θ : auxDef_12653 n → auxDef_6726}
  {Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)} {e : auxDef_6726 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (auxDef_12653 n)} {R : Finset (auxDef_12653 n)} {F : auxDef_5114 n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure AuxNs3575 (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  aux_sym_10153 : ∀ i j, β (u i) (u j) = 0
  aux_sym_4028 : ∀ i j, β (v i) (v j) = 0
  aux_sym_6921 : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem AuxNs3575.lin_indep_lem (h_step_46013 : ∀ x y,
    β x y = -β y x) (G : AuxNs3575 β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.aux_sym_4028, G.aux_sym_6921] using congrArg (fun x => β x (v i)) ha
  · simpa [G.aux_sym_10153, G.aux_sym_6921] using congrArg (β (u i)) ha

theorem AuxNs3575.option_exists_lem (alt : ∀ x y, β x y = -β y x) (nd : ∀ x,
    (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : AuxNs3575 β Λ u v) {w : W}
      (hΛ : w ∈ Λ)
    (hw : linearMapSumDef_2 β u v w ≠ 0) :
      ∃ u' v' : Option κ → W, AuxNs3575 β Λ u' v' := by
  have aux_sym_7407 : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.aux_sym_6921]; split_ifs <;> simp
  have aux_sym_8686 : ∀ w j, β (linearMapSumDef_2 β u v w) (u j) = 0 ∧
    β (linearMapSumDef_2 β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [linearMapSumDef_2, LinearMap.sum_apply, G.aux_sym_10153, G.aux_sym_4028, G.aux_sym_6921, aux_sym_7407]
  have aux_sym_10448 : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, linearMapSumDef_2 β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => aux_sym_10448 hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => aux_sym_10448 hw (G.mem i).1 (G.mem i).2))
  have hx := aux_sym_8686 w
  have hx' := mem w hΛ
  generalize linearMapSumDef_2 β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, aux_sym_2778, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := aux_sym_8686 y
  have a : β x (linearMapSumDef_2 β u v y) = d := by simp [linearMapSumDef_2, hx, y2]
  have hy' := mem y aux_sym_2778
  generalize linearMapSumDef_2 β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have aux_sym_2220 : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, aux_sym_2220 hx, G.aux_sym_10153]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, aux_sym_2220 hy, G.aux_sym_4028]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, aux_sym_2220 hy, G.aux_sym_6921]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem aux_eq_zero_lem_486 [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      AuxNs3575 β Λ u v ∧ ∀ w ∈ Λ, linearMapSumDef_2 β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      AuxNs3575 β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.option_exists_lem alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.lin_indep_lem alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def aux_sym_4964 (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (auxDef_12653 n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def linearMapDef_99 (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (auxDef_12653 n) :=
  LinearMap.mk₂ ℚ auxDef_2073 (fun _ _ _ => by simp [auxDef_2073]; ring) (fun _ _ _ => by
    simp [auxDef_2073]; ring)
    (fun _ _ _ => by simp [auxDef_2073]; ring) fun _ _ _ => by simp [auxDef_2073]; ring

omit [DecidableEq n] in
theorem aux_eq_lem_11876 (a : auxDef_12653 n) :
    ∀ i, (aux_sym_4964 n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [aux_sym_4964]

theorem aux_eq_lem_15944 (a : auxDef_12653 n) (i : n) :
    auxDef_2073 a (aux_sym_4964 n (.inr i)) = a.1 i ∧
      auxDef_2073 a (aux_sym_4964 n (.inl i)) = -a.2 i := by
  simp [aux_sym_4964, auxDef_2073, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem aux_eq_lem_7994 (a b : auxDef_12653 n) :
    linearMapDef_99 n a b = -linearMapDef_99 n b a := by
  simp [linearMapDef_99, auxDef_2073, dotProduct_comm]

omit [DecidableEq n] in
theorem aux_iff_lem_284 {a : auxDef_12653 n} :
    a ∈ auxDef_6338 n ↔ ∀ i, ∃ z : ℤ, (aux_sym_4964 n).repr a i = z := by
  simp [auxDef_6338, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    aux_eq_lem_11876,
    eq_comm]

theorem aux_mem_lem_1193 (i) : aux_sym_4964 n i ∈ auxDef_6338 n :=
    aux_iff_lem_284.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem aux_eq_lem_8726 {a b : auxDef_12653 n}
    (ha : a ∈ auxDef_6338 n) (hb : b ∈ auxDef_6338 n) : ∃ z : ℤ, auxDef_2073 a b = z := by
  choose x hx using aux_iff_lem_284.1 ha
  choose y hy using aux_iff_lem_284.1 hb
  simp only [aux_eq_lem_11876] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [auxDef_2073, dotProduct, ← hx, ← hy]

theorem aux_eq_zero_lem_1534 {ι : Type} (v : Module.Basis ι ℚ (auxDef_12653 n))
    {a : auxDef_12653 n} (h : ∀ i, auxDef_2073 (v i) a = 0) :
    a = 0 := by
  have : (linearMapDef_99 n).flip a = 0 := v.ext h
  have k := fun i => (aux_eq_lem_7994 a (aux_sym_4964 n i)).trans
    (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (aux_eq_lem_15944 a i).1.symm.trans
    ((k _).trans neg_zero))
    (funext fun i =>
      neg_eq_zero.1 ((aux_eq_lem_15944 a i).2.symm.trans ((k _).trans neg_zero)))

end aux_sym_4781.AuxNs5210

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : intermediateFieldDef_80} [NumberField M]
  {E : ℚ → auxDef_6726} {θ : auxDef_12653 n → auxDef_6726} {Φ : auxDef_8156 M →* AddMonoid.End
    (auxDef_12653 n ⧸ auxDef_6338 n)} {θ' : auxDef_12653 n' → auxDef_6726}
  {Φ' : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n' ⧸ auxDef_6338 n')} {e : auxDef_6726 →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem aux_eq_lem_14605 (a b : auxDef_12653 n) :
    auxDef_2073 a b = -auxDef_2073 b a := by simp [auxDef_2073, dotProduct_comm]

theorem aux_mem_lem_794 {l : ℕ} (aux_sym_7933 : l ≠ 0) {Q : AddSubgroup (auxDef_12653 n)}
    (h : auxDef_6338 n ≤ Q) {x : auxDef_12653 n}
    (hx : l • x ∈ auxDef_6338 n) (k : ∀ b ∈ auxDef_6338 n,
      (∀ y ∈ Q, l • y ∈ auxDef_6338 n → ∃ z : ℤ, auxDef_2073 b y = z) →
      ∃ z : ℤ, auxDef_2073 x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : auxDef_12653 n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_7933
  have key : ∀ y : auxDef_12653 n, l • y ∈ auxDef_6338 n →
    (f y = 0 ↔ ∃ z : ℤ, auxDef_2073 y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := aux_iff_lem_500.1 hy
    choose u hu using h1
    choose v aux_sym_6589 using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace aux_sym_6589 : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (aux_sym_6589 i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : auxDef_12653 n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : auxDef_12653 n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← aux_sym_6589] <;>
        field_simp
    have e' : auxDef_2073 y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [auxDef_2073, dotProduct, ← hu, ← aux_sym_6589, mul_assoc, mul_left_comm]
    have : f y = (auxDef_2073 y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ auxDef_6338 n → ∃ z : ℤ, auxDef_2073 (-(l • t), l • s) y = z :=
    fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [aux_eq_lem_14605, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (aux_mem_lem_724 fun y a =>
    q y (h a) (nsmul_mem a l)) q))

end aux_sym_4781.AuxNs5210

end

end

section

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5247
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace aux_sym_4781.AuxNs5210

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediateFieldDef_80} [NumberField M] {e : auxDef_7082 →+* ℂ} {ε : ℚ →
    auxDef_7082}

structure MatrixRingHomComplexStruct2 (M : intermediateFieldDef_80) (e : auxDef_7082 →+* ℂ) (ε : ℚ →
    auxDef_7082) (n : Type) [Fintype n] [DecidableEq n] where
  θ : auxDef_12653 n → auxDef_7082
  Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)
  Ω : Matrix n n ℂ
  c : ℂ
  aux_sym_7835 : LinearMapRingHomComplexStruct ε θ Φ
  aux_sym_5355 : MatrixRingHomComplexStruct e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_11700 (t : ℚ) (a : auxDef_12653 n) :
    aux_sym_10426 (t • a) = (t : ℝ) • aux_sym_10426 a := by ext <;> simp [aux_sym_10426]

structure AuxNs1178 (Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n))
    (l : ℕ) (L : AddSubgroup (auxDef_12653 n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, auxDef_2073 a b = z
  le : ∀ a ∈ L, l • a ∈ auxDef_6338 n
  aux_sym_472 : ∀ g (a a' : auxDef_12653 n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end aux_sym_4781.AuxNs5210

end

end

section
open aux_sym_4781.AuxNs92
open Module Matrix
noncomputable section
namespace aux_sym_4781.AuxNs5210.AuxNs3220

theorem eq_of_ring_hom_complex_lem_62 (e : auxDef_6726 →+* ℂ) :
    ∃ E : ℚ → auxDef_6726, ∀ t, e (E t) = complexExpDef_7 t := by
  choose E hE using fun t : ℚ => eq_of_ring_hom_complex_lem_75 e (aux_lem_16873 t)
  exact ⟨E, hE⟩

end aux_sym_4781.AuxNs5210.AuxNs3220

end

end

section
open aux_sym_4781.AuxNs92
open Module Matrix
open scoped InnerProductSpace
noncomputable section
namespace aux_sym_4781.AuxNs5210

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediateFieldDef_80} [NumberField M] {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726}

theorem linear_map_lem_15 : matrixComplexDef_184 Ω Ω (LinearMap.id : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n) :=
  ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem of_matrix_linear_map_lem_9 {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    {φ : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n'}
    {ψ : auxDef_12653 n' →ₗ[ℚ] auxDef_12653 m} (k : matrixComplexDef_184 Ω Ω' φ)
      (k' : matrixComplexDef_184 Ω' W ψ) : matrixComplexDef_184 Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def linearMapDef_60 (i : ι) : auxDef_12653 (m i) →ₗ[ℚ] auxDef_12653 (Σ i, m i) where
  toFun a := auxDef_7158 (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

theorem aux_eq_lem_703 (i j : ι) (a : auxDef_12653 (m j)) :
    linearMapDef_21 i (linearMapDef_60 j a) = Pi.single (M := fun i => auxDef_12653 (m i)) j a i :=
  rfl

theorem aux_lem_20010 (i : ι) :
    matrixComplexDef_184 (blockDiagonal' W) (W i) (linearMapDef_21 i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (aux_eq_lem_10786 (aux_sym_10426 a) i).symm⟩

theorem aux_lem_6587 (i : ι) :
    matrixComplexDef_184 (W i) (blockDiagonal' W) (linearMapDef_60 i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i),
      fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (aux_eq_lem_10786 (Ω := W) (aux_sym_10426 (linearMapDef_60 i a)) j) x).trans
      ?_
    exact congrFun (Pi.apply_single (fun j => complexDef_274 (W j)) (fun _ => map_zero _) i a j) x⟩

theorem eq_of_linear_map_lem_35 (y : ∀ i, auxDef_12653 (m i) →ₗ[ℚ] auxDef_12653 (m i)) (i a) :
    linearMapDef_21 i (linearMapDef_40 y a) = y i (linearMapDef_21 i a) := rfl

end

end aux_sym_4781.AuxNs5210

end

end

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5247
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace aux_sym_4781.AuxNs5210

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediateFieldDef_80} [NumberField M] {e : auxDef_7082 →+* ℂ} {ε : ℚ →
    auxDef_7082}

theorem AuxNs1178.aux_mem_lem_30 {Φ : auxDef_8156 M →* AddMonoid.End
    (auxDef_12653 n ⧸ auxDef_6338 n)} {l : ℕ} {L : AddSubgroup (auxDef_12653 n)}
    (h : AuxNs1178 Φ l L) {a : auxDef_12653 n} (ha : a ∈ auxDef_6338 n) : l • a ∈ L :=
      (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := aux_eq_lem_8726 ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change linearMapDef_99 n _ _ = linearMapDef_99 n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem AuxNs1178.linear_map_iff_lem_6 {Φ : auxDef_8156 M →* AddMonoid.End
    (auxDef_12653 n ⧸ auxDef_6338 n)} {l : ℕ} {L : AddSubgroup (auxDef_12653 n)}
    (h : AuxNs1178 Φ l L) : ∃ T : auxDef_12653 n ≃ₗ[ℚ] auxDef_12653 n,
      (∀ a b, auxDef_2073 (T a) (T b) = auxDef_2073 a b) ∧ ∀ a, T a ∈ L ↔
        a ∈ auxDef_6338 n := by
  have hl := h.ne
  have aux_sym_7933 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ auxDef_6338 n, l • a ∈ L := fun _ => h.aux_mem_lem_30
  obtain ⟨κ, _, _, u, v, G, hG⟩ :=
    aux_eq_zero_lem_486 (β := linearMapDef_99 n) (Λ := L) aux_eq_lem_7994
    (fun x hx =>
    aux_eq_zero_lem_1534 (aux_sym_4964 n) fun i => by
      have := hx _ (m _ (aux_mem_lem_1193 i))
      rw [map_nsmul, aux_eq_lem_7994] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (aux_sym_4964 n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ aux_sym_7933, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (aux_mem_lem_1193 i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.lin_indep_lem aux_eq_lem_7994) sp
  have c := Fintype.card_congr ((aux_sym_4964 n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (aux_sym_4964 n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (aux_sym_4964 n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (aux_sym_4964 n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (linearMapDef_99 n).comp T T = linearMapDef_99 n :=
    LinearMap.BilinForm.ext_basis (aux_sym_4964 n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.aux_sym_10153]
      simp [linearMapDef_99, aux_sym_4964, auxDef_2073]
    · rw [t1, t2, G.aux_sym_6921]
      simp [linearMapDef_99, aux_sym_4964, auxDef_2073, Pi.single_apply, eq_comm]
    · rw [t2, t1, aux_eq_lem_7994, G.aux_sym_6921]
      simp [linearMapDef_99, aux_sym_4964, auxDef_2073, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.aux_sym_4028]
      simp [linearMapDef_99, aux_sym_4964, auxDef_2073])
  replace k : ∀ a b, auxDef_2073 (T a) (T b) = auxDef_2073 a b :=
    fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => aux_iff_lem_284.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [aux_eq_lem_11876, Sum.elim_inl, ← (aux_eq_lem_15944 a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (aux_eq_lem_15944 a i).2] at hz
      exact ⟨-z, by rw [aux_eq_lem_11876, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (aux_sym_4964 n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := aux_iff_lem_284.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end aux_sym_4781.AuxNs5210

end

end

section
open aux_sym_4781.AuxNs92
open Module Matrix
noncomputable section
namespace aux_sym_4781.AuxNs5210.AuxNs3220

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev auxDef_7828 (L : intermediateFieldDef_80) (n : Type) :=
  auxDef_8156 L →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)

def auxDef_13986 {L : intermediateFieldDef_80} (E : ℚ → auxDef_6726) (θ : auxDef_12653 n →
    auxDef_6726) (Φ : auxDef_7828 L n) : Prop :=
  ∀ τ (a a' : auxDef_12653 n), Φ τ a = a' → ∃ c : auxDef_6726, c ≠ 0 ∧
    (fun b => τ.1 (auxDef_12635 4 E θ a b)) = c • auxDef_12635 4 E θ a'

end aux_sym_4781.AuxNs5210.AuxNs3220

end

end

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs5210

variable {K M L : intermediateFieldDef_80} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4790 K}
    {e : auxDef_6726 →+* ℂ}
  {ε : ℚ → auxDef_6726} {g l : ℕ} {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n ι : Type}
    [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)}

theorem aux_eq_zero_lem_1995 {N g : ℕ} (aux_sym_3759 : N ≠ 0) :
    {y : auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g) | N • y = 0}.Finite ∧
    {y : auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g) | N • y = 0} ⊆
      Set.range fun b : auxDef_246 (Fin g) N =>
        (auxDef_8180 b : auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := aux_mem_lem_1571 aux_sym_3759 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end aux_sym_4781.AuxNs5210

end

end

end
