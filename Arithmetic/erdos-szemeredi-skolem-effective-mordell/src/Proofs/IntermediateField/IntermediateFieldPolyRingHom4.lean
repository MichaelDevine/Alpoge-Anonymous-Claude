module
public import Proofs.MvPolynomial.MvpolyPolyRingHomLe8
public import Proofs.Polynomial.PolyCoeffEq
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k : Type} [Field k]

theorem poly_alg_hom_lem_31 {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    Irreducible (G.map (algebraMap k[X] (RatFunc k))) :=
  (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 h

theorem exists_of_poly_lem_4 {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : aux_sym_6047 k K) (ξ υ : K), AuxNs2547 ξ υ G := by
  set f := G.map (algebraMap k[X] (RatFunc k))
  have hf := poly_alg_hom_lem_31 hm h
  have : Fact (Irreducible f) := ⟨hf⟩
  set ξ : AdjoinRoot f := algebraMap (RatFunc k) (AdjoinRoot f) RatFunc.X
  set υ : AdjoinRoot f := AdjoinRoot.root f
  have hinj : Function.Injective (algebraMap (RatFunc k) (AdjoinRoot f)) :=
    RingHom.injective (algebraMap (RatFunc k) (AdjoinRoot f))
  have hT : Transcendental k ξ := (transcendental_algebraMap_iff hinj).2 RatFunc.transcendental_X
  have hX : ∀ p : k[X], aeval ξ p = algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) := by
    intro p
    rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have aux_sym_398 : ∀ u : k[X][Y], aevalAeval ξ υ u = aeval υ (u.map (algebraMap k[X] (RatFunc k))) := by
    intro u
    induction u using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C,
        aevalAeval_Y, hX]
  have h0 : aevalAeval ξ υ G = 0 := by rw [aux_sym_398, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htop : adjoin k {ξ, υ} = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    have hξ : ξ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have h_step_11329 : υ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have aux_sym_10215 : ∀ p : k[X], algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) ∈
        adjoin k {ξ, υ} := by
      intro p
      rw [← hX]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hξ n)
    have aux_sym_8683 : ∀ r : RatFunc k, algebraMap (RatFunc k) (AdjoinRoot f) r ∈ adjoin k {ξ, υ} := by
      intro r
      rw [← RatFunc.num_div_denom r, map_div₀]
      exact div_mem (aux_sym_10215 _) (aux_sym_10215 _)
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (aux_sym_8683 a) (pow_mem h_step_11329 n)
  have hP : AuxNs2547 ξ υ G := of_poly_alg_hom_lem_14 hT hm h0 htop hf
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, ⟨⟨ξ, hT, hP.aux_lem_142⟩⟩, ξ, υ, hP⟩

theorem AuxNs38.Core.irreducible {σ : AuxNs38} {x : σ.AuxInd2 → k} (h : AuxNs38.Core x) (hk : AuxNs2901 k σ.auxDef_1669)
    (c : σ.Γ) : Irreducible (AuxNs38.aux_sym_4716 x c) := by
  have hn := aux_le_lem_2594 σ
  refine of_poly_coeff_lem_28 (poly_lem_7 x c) (poly_eq_lem_143 x c) (by omega)
    (fun j => ((aux_lem_20963 x c).poly_coeff_le_lem_37 j).trans (Nat.sub_le _ _)) hk ?_
  intro u hY h_step_45997 hdvd
  obtain ⟨a, rfl⟩ := sum_eq_of_poly_coeff_lem hY h_step_45997
  rw [sum_eq_of_poly_finset_lem_15] at hdvd
  rw [(h.irred c).aux_eq_zero_lem_32 (poly_lem_7 x c) hdvd]
  simp

theorem AuxNs38.Core.aux_lem_32638 {σ : AuxNs38} {x : σ.AuxInd2 → k} (h : AuxNs38.Core x) (hk : AuxNs2901 k σ.auxDef_1669) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : aux_sym_6047 k K) (ξ υ : K),
      AuxNs2547 ξ υ (AuxNs38.polyDef_45 x) :=
  exists_of_poly_lem_4 (AuxNs38.poly_lem_7 x _) (h.irreducible hk _)

end aux_sym_5167.aux_sym_3096
