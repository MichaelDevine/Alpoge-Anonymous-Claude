module
public import Proofs.NumberField.NumberFieldMvpolyFinset9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def mvpolyAlgHomOptionDef {k : Type} [Field k] (θ : k) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) :
    aux_sym_4987 r B → F :=
  aux_sym_6358 (algebraMap k F θ) (fun l => z l / z o) e
    (aeval (fun l => z l / z o) (aux_sym_9076 θ qs))

structure AuxNs6080 (G : ℕ → ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (μ : MvPolynomial Unit ℤ)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (B : Finset (Fin (r + 1))) (m₀ : ℕ) : Type 1 where
  Z : AuxNs455 k r
  aux_sym_1826 : Z.o = o
  T : Finset (aux_sym_4987 r B)
  aux_sym_6104 : aux_sym_4987 r B → MvPolynomial (aux_sym_4987 r B) ℤ
  m : ℕ
  aux_sym_2600 : m ≤ (auxDef_10971 (auxDef_6495 G))^[Fintype.card (aux_sym_4987 r B)] m₀
  aux_sym_4744 : m₀ ≤ m
  fld_325 : T ⊆ aux_sym_452 o
  keep : ∀ i ∉ aux_sym_452 o, aux_sym_6104 i = mvpolyOptionDef_12 μ qs e o i
  etale : mvpolyFinsetAevalDef_14 T aux_sym_6104 (mvpolyAlgHomOptionDef θ qs e z o)
  bounded : ∀ i ∉ T, aux_sym_388 m (aux_sym_6104 i)
  fld_2884 : ¬ aux_sym_6190 (auxDef_6495 G m) fun t : T => mvpolyAlgHomOptionDef (B := B) θ qs e z o t.1
  w : aux_sym_4987 r B → Z.K
  fld_1064 : ∀ l, w (aux_sym_4987.aux_sym_271 l) = Z.ξ l
  alg_hom_fld_21 : w aux_sym_4987.aux_sym_153 = algebraMap k Z.K θ
  spec : AuxNs3351 w (mvpolyAlgHomOptionDef θ qs e z o)
  rel : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  free : Fin Z.n ≃ T
  dual : ∀ s t, Z.D s (w (free t)) = if s = t then 1 else 0
  size : ∀ i, aux_sym_9536 (G m) (fun t : T => w t) (w i)
  eqns : ∀ i, aeval Z.ξ (ρ i) = 0
  points : ∀ 𝒢 : Finset Z.K, Field.AuxNs1384 (G^[12] m) (fun t : T => w t) 𝒢 →
    ∃ φ : aux_sym_5167.V.AuxStruct13 Z.K F,
      Z.AuxNs5610 𝒢 z φ ∧ ∀ i, w i ∈ φ.A ∧ φ.val (w i) = mvpolyAlgHomOptionDef θ qs e z o i

section Relations
variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀)

theorem AuxNs6080.aeval_eq_zero_lem_19 {i : aux_sym_4987 r B} (hi : i ∉ aux_sym_452 o) :
    aeval aux_sym_5538.w (mvpolyOptionDef_12 μ qs e o i) = 0 := by
  rw [← aux_sym_5538.keep i hi]
  exact aux_sym_5538.rel i fun h => hi (aux_sym_5538.fld_325 h)

theorem AuxNs6080.aux_eq_lem_3612 (l : Fin (r + 1)) (b : B) :
    aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b) * aux_sym_5538.Z.ξ b = aux_sym_5538.Z.ξ l := by
  have h := aux_sym_5538.aeval_eq_zero_lem_19 (i := aux_sym_4987.aux_decl_310 l b)
    (by simp [aux_sym_452, aux_sym_4987.aux_decl_310, aux_sym_4987.aux_sym_271])
  simp only [mvpolyOptionDef_12, aux_sym_4987.aux_decl_310, map_sub, map_mul, aeval_X] at h
  rw [← aux_sym_5538.fld_1064, ← aux_sym_5538.fld_1064]
  exact sub_eq_zero.mp h

theorem AuxNs6080.aux_eq_lem_15344 (l : Fin (r + 1)) (b : B) :
    aux_sym_5538.w (aux_sym_4987.shift l b) = 1 + aux_sym_5538.w (aux_sym_4987.aux_decl_310 l b) := by
  have h := aux_sym_5538.aeval_eq_zero_lem_19 (i := aux_sym_4987.shift l b)
    (by simp [aux_sym_452, aux_sym_4987.shift, aux_sym_4987.aux_sym_271])
  simp only [mvpolyOptionDef_12, aux_sym_4987.shift, map_sub, map_one, aeval_X] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

theorem AuxNs6080.aeval_eq_lem_50 (b : B) :
    aux_sym_5538.w (aux_sym_4987.aux_decl_265 b) * aux_sym_5538.Z.ξ b ^ e = aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs) := by
  have h := aux_sym_5538.aeval_eq_zero_lem_19 (i := aux_sym_4987.aux_decl_265 b)
    (by simp [aux_sym_452, aux_sym_4987.aux_decl_265, aux_sym_4987.aux_sym_271])
  simp only [mvpolyOptionDef_12, aux_sym_4987.aux_decl_265, map_sub, map_mul, map_pow, aeval_X] at h
  rw [sub_eq_zero, option_aeval_eq_of_mvpoly_lem_11, aux_sym_5538.alg_hom_fld_21] at h
  simp only [aux_sym_5538.fld_1064] at h
  rw [aeval_of_mvpoly_lem_96]
  exact h

theorem AuxNs6080.aux_eq_lem_16306 : aux_sym_5538.Z.ξ o = 1 :=
  (congrArg aux_sym_5538.Z.ξ aux_sym_5538.aux_sym_1826).symm.trans aux_sym_5538.Z.one

theorem AuxNs6080.aux_ne_zero_lem_1091 (b : B) : aux_sym_5538.Z.ξ b ≠ 0 := by
  have h := aux_sym_5538.aux_eq_lem_3612 o b
  rw [aux_sym_5538.aux_eq_lem_16306] at h
  exact right_ne_zero_of_mul_eq_one h

theorem AuxNs6080.card_le_lem_142 : Fintype.card aux_sym_5538.T ≤ r := by
  rw [Fintype.card_coe]
  refine (Finset.card_le_card aux_sym_5538.fld_325).trans (Finset.card_image_le.trans ?_)
  simp

theorem AuxNs6080.aux_sym_9024 : aux_sym_5538.Z.n ≤ r := by
  have h := Fintype.card_congr aux_sym_5538.free
  rw [Fintype.card_fin] at h
  exact h ▸ aux_sym_5538.card_le_lem_142

end Relations

end aux_sym_7037

end AuxNs3019.AuxNs4389
