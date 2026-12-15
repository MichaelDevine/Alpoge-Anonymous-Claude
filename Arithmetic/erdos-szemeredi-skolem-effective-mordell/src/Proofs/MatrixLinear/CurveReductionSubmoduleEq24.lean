module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearEqPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}

theorem submodule_eq_lem_24 [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {K : Type} [Field K] [Algebra K L] {x : L}
    (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x))
    (hK : adjoin coreArithmeticDef_352 (Set.range fun f : K => R.combinatoricsGraphDef_30 (algebraMap K L f)) = ⊤) :
    Submodule.span coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ (Set.range fun f : K => R.combinatoricsGraphDef_30 (algebraMap K L f)) = ⊤ := by
  have := separable_exists_lem_6 hx
  set S := Set.range fun f : K => R.combinatoricsGraphDef_30 (algebraMap K L f)
  have hmul : ∀ {a b : MatrixLinearNs380}, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    by_cases hf : algebraMap K L f ∈ R.W
    · by_cases hg : algebraMap K L g ∈ R.W
      · exact ⟨f * g, by dsimp only; rw [map_mul, R.polynomial_rings_eq_lem_2366 hf hg]⟩
      · exact ⟨0, by simp [R.artin_galois_eq_zero_lem_152 hg]⟩
    · exact ⟨0, by simp [R.artin_galois_eq_zero_lem_152 hf]⟩
  have matrix_linear_le_lem_796 : (1 : MatrixLinearNs380) ∈ S := ⟨1, by simp⟩
  let M : Submonoid MatrixLinearNs380 := ⟨⟨S, hmul⟩, matrix_linear_le_lem_796⟩
  have htop : adjoin coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ adjoin coreArithmeticDef_352 S := hK ▸ IntermediateField.mem_top
    have hle : adjoin coreArithmeticDef_352 S ≤ (adjoin coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ S).restrictScalars coreArithmeticDef_352 :=
      adjoin_le_iff.2 fun s hs => subset_adjoin _ S hs
    exact hle hz
  have h := congrArg (fun E => Subalgebra.toSubmodule E.toSubalgebra) htop
  rw [adjoin_toSubalgebra_of_isAlgebraic fun s _ => Algebra.IsAlgebraic.isAlgebraic s,
    Algebra.adjoin_eq_span, show S = (M : Set MatrixLinearNs380) from rfl, Submonoid.closure_eq] at h
  exact h

theorem ArtinGaloisNs1984.matrix_linear_exists_lem_230 [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {K : Type} [Field K] [Algebra K L] {x : K}
    (hx : R.ArtinGaloisNs1984 (algebraMap K L x))
    (hK : adjoin coreArithmeticDef_352 (Set.range fun f : K => R.combinatoricsGraphDef_30 (algebraMap K L f)) = ⊤) :
    ∃ (n : ℕ) (y : Fin (n + 1) → K), R.IsFrame (algebraMap K L x) fun j => algebraMap K L (y j) := by
  have := separable_exists_lem_6 hx.transcendental
  set S := Set.range fun f : K => R.combinatoricsGraphDef_30 (algebraMap K L f)
  obtain ⟨b, h_le_hyp_6578, h_mem_hyp_2074, hli⟩ := exists_linearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 (algebraMap K L x)⟯ S
  have hfin : Finite b := hli.finite
  have coeff_ne_zero_of_val_lem : Nonempty b := by
    by_contra hb
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at hb
    have h := h_mem_hyp_2074.trans (submodule_eq_lem_24 hx.transcendental hK)
    rw [hb, Submodule.span_empty] at h
    exact bot_ne_top h
  obtain ⟨n, hn⟩ : ∃ n, Nat.card b = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let e : Fin (n + 1) ≃ b := ((Finite.equivFin b).trans (finCongr hn)).symm
  let y : Fin (n + 1) → K := fun j => (h_le_hyp_6578 (e j).2).choose
  have hy : (fun j => R.combinatoricsGraphDef_30 (algebraMap K L (y j))) = fun j => ((e j : b) : MatrixLinearNs380) :=
    funext fun j => (h_le_hyp_6578 (e j).2).choose_spec
  refine ⟨n, y, hx, fun j => ?_, ?_, ?_⟩
  · by_contra h
    have h0 := hli.ne_zero (e j)
    rw [← congrFun hy j, R.artin_galois_eq_zero_lem_152 h] at h0
    exact h0 rfl
  · rw [hy]
    exact hli.comp e e.injective
  · rw [hy, show (fun j => ((e j : b) : MatrixLinearNs380)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ,
      Set.image_univ, Subtype.range_coe, h_mem_hyp_2074]
    exact submodule_eq_lem_24 hx.transcendental hK

theorem ArtinGaloisNs1984.finrank_matrix_exists_of_submodule_lem [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {x : L} (hx : R.ArtinGaloisNs1984 x) :
    ∃ (n : ℕ) (y : Fin (n + 1) → L), R.IsFrame x y := by
  obtain ⟨n, y, h⟩ := ArtinGaloisNs1984.matrix_linear_exists_lem_230 (K := L) (x := x)
    (by rwa [Algebra.algebraMap_self, RingHom.id_apply]) (by
    rw [eq_top_iff]
    intro z _
    obtain ⟨f, -, rfl⟩ := R.artin_galois_exists_lem_348 z
    exact subset_adjoin _ _ ⟨f, by simp only [Algebra.algebraMap_self, RingHom.id_apply]⟩)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact ⟨n, y, h⟩

theorem ArtinGaloisNs2934.finrank_matrix_exists_of_submodule_lem [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {K : Type} [Field K] [Algebra K L] (h : R.ArtinGaloisNs2934 K) :
    ∃ (x : K) (n : ℕ) (y : Fin (n + 1) → K), R.IsFrame (algebraMap K L x) fun j => algebraMap K L (y j) := by
  obtain ⟨x, hx⟩ := h.prop_fld_1206
  exact ⟨x, hx.matrix_linear_exists_lem_230 h.artin_galois_eq_lem_5068⟩

theorem ArtinGaloisNs1984.finrank_eq_lem_116 [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {x y : L} (hx : R.ArtinGaloisNs1984 x) (hy : y ∈ R.W)
    (hgen : adjoin coreArithmeticDef_352 {R.combinatoricsGraphDef_30 x, R.combinatoricsGraphDef_30 y} = ⊤) :
    R.IsFrame x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := separable_exists_lem_6 hx.transcendental
  have htop : coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯⟮R.combinatoricsGraphDef_30 y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := coreArithmeticDef_352), adjoin_simple_adjoin_simple]
    exact hgen
  have hint : IsIntegral coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ (R.combinatoricsGraphDef_30 y) := .of_finite _ _
  have IsPolyCoeffNatDegLePred6 : (minpoly coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ (R.combinatoricsGraphDef_30 y)).natDegree = finrank k⟮x⟯ L := by
    rw [← adjoin.finrank hint, htop, finrank_top', hx.finrank_eq]
  have hli : LinearIndependent coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ fun j : Fin (finrank k⟮x⟯ L) => R.combinatoricsGraphDef_30 y ^ (j : ℕ) := by
    rw [← IsPolyCoeffNatDegLePred6]
    exact linearIndependent_pow _
  have hres : (fun j : Fin (finrank k⟮x⟯ L) => R.combinatoricsGraphDef_30 (y ^ (j : ℕ))) =
      fun j : Fin (finrank k⟮x⟯ L) => R.combinatoricsGraphDef_30 y ^ (j : ℕ) :=
    funext fun j => R.abs_ne_zero_lem_310 _ _
  refine ⟨hx, fun j => pow_mem hy _, ?_, ?_⟩
  · rw [hres]
    exact hli
  · rw [hres]
    exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hx.finrank_eq])

theorem ArtinGaloisNs1984.finrank_eq_lem_8 [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {x : L} (hx : R.ArtinGaloisNs1984 x)
    (hs : IsDerivCoeffExistsPred2 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) :
    ∃ y ∈ R.W, R.IsFrame x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := separable_exists_lem_6 hx.transcendental
  have : Algebra.IsSeparable coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ MatrixLinearNs380 := hs.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ MatrixLinearNs380
  obtain ⟨y, hy, rfl⟩ := R.artin_galois_exists_lem_348 α
  refine ⟨y, hy, hx.finrank_eq_lem_116 hy ?_⟩
  rw [← adjoin_simple_adjoin_simple, hα, restrictScalars_top]

end MatrixLinearNs112

end Arithmetic2.CurveReduction
