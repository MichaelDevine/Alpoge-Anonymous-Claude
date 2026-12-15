module
public import Proofs.ArtinGalois.ArtinGaloisNs2960CoreArithmeticNs1480

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial IntermediateField

namespace ArtinGaloisNs106

def coreArithmeticDef_1888 (b : ℕ) : ℕ := b.factorial * (3 * (b * (b.factorial * 2)))

def artinGaloisDef_618 (b : ℕ) : ℕ :=
  2 * (b + (coreArithmeticDef_1888 b + (coreArithmeticDef_1888 b + (b * 2 + (b * b + (1 + (coreArithmeticDef_1888 b + 1) ^ b * 3))))))

def polynomialRingsDef_764 (G : ℕ → ℕ) (b : ℕ) : ℕ := b + G b

theorem inj_card_le_lem {d b : ℕ} (h : d ≤ b) : Fintype.card (LinearRecurrenceSymbolsNs d) ≤ coreArithmeticDef_1888 b := by
  have inj : Function.Injective fun a : LinearRecurrenceSymbolsNs d => (a.perm, a.coord, a.start, a.sumDef_184, a.shift) := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool, coreArithmeticDef_1888]
  have hf := Nat.factorial_le h
  gcongr

theorem card_le_lem_394 {d s b : ℕ} (hd : d ≤ b) (hs : s ≤ b) (S : Finset (Frame d s)) :
    Fintype.card (LinearRecurrenceStruct22 d s S) ≤ artinGaloisDef_618 b := by
  have hc := inj_card_le_lem hd
  have hS : Fintype.card S ≤ (coreArithmeticDef_1888 b + 1) ^ b := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hc) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, artinGaloisDef_618]
  gcongr

theorem artin_galois_prop_lem_1580 (hH : IsMvpolyPolyLePred26) {X a b s : ℕ} {K : artinGaloisDef_462 s} {f : K} (hX : 2 ≤ X) (h : ArtinGaloisClosureNs X a f)
    (hab : a ≤ b) : ArtinGaloisClosureNs X b f := by
  obtain ⟨y, z, hy, hz, IsMatrixSumEqPred2, sz, h_step_hyp_21172, e⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 IsMatrixSumEqPred2 hab, (hH s X a b z z hX).1 sz hab, h_step_hyp_21172, e⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_142 {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (f : R →+* S) (v : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval v P) = aeval (fun i => f (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ R), eq_intCast (algebraMap ℤ S), map_intCast]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP, aeval_X, aeval_X]

theorem artin_galois_eq_lem_5224 {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : ArtinGaloisNs2150 X b s d t c) :
    𝔽.core_arithmetic_eq_lem_15304 ^ d.factorial = 1 := by
  apply Subtype.ext
  have e := congrArg (fun y : artinGaloisDef_1112 s => (y : artinGaloisDef_666 s)) 𝔽.hζ.2.1
  simpa [ArtinGaloisNs2150.core_arithmetic_eq_lem_15304] using e

theorem mvpoly_poly_eq_lem_1982 {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : ArtinGaloisNs2150 X b s d t c)
    (j : Fin s) : ∃ P : MvPolynomial (Fin d) ℤ, aeval 𝔽.conj P = mvpolyPolyDef_882 (artinGaloisDef_1560 𝔽.Θ) j := by
  obtain ⟨P, hP⟩ := 𝔽.coords j
  refine ⟨P, (algebraMap (artinGaloisDef_1560 𝔽.Θ) (artinGaloisDef_666 s)).injective ?_⟩
  have hc : (fun i => algebraMap (artinGaloisDef_1560 𝔽.Θ) (artinGaloisDef_666 s) (𝔽.conj i)) =
      fun i => (𝔽.y i : artinGaloisDef_666 s) / 𝔽.g₀ := by
    funext i
    rw [ArtinGaloisNs2150.conj, map_div₀, map_intCast]
    rfl
  rw [artin_galois_eq_of_mvpoly_poly_lem_142, hc, hP, mvpolyPolyDef_882, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rfl

end ArtinGaloisNs106
open ArtinGaloisNs106

def coreArithmeticDef_1694 (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  polynomialRingsDef_764 G (polynomialRingsDef_764 G (polynomialRingsDef_764 G (polynomialRingsDef_764 G (polynomialRingsDef_764 G b))) + artinGaloisDef_618 b) + (G b + b).factorial

theorem artin_galois_prop_lem_2336 {G G' : ℕ → ℕ} (hH : IsMvpolyPolyLePred26) (hS : MvpolyPolyDerivStruct30) (hF : IsFinrankLePred54 G)
    (hD : IsArtinGaloisEqPred860) (hT : WittSubspaceNs724 G) (hR : IsCardNatDegLePred2 G) (hV : IsArtinGaloisLePred96 G) (hA : IsArtinGaloisNeZeroPred32 G) (hM : IsArtinGaloisExistsPred510)
    (hP : SchemesCurvesNs124) (hQ : IsMvpolyPolyMatrixExistsPred64) (hG : ∀ b, coreArithmeticDef_1694 G b ≤ G' b) : IsGaloisFinrankExistsPred G' := by
  intro X b s r d F _ _ x₀ S₀ hd hsr h0 h1 hX hdb hs
  have finrank_le_lem_260 : s ≤ b := by omega
  have σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  obtain ⟨𝔽⟩ := hF X b s r d F x₀ S₀ σ hd hsr (by omega) hX hdb
  haveI : FiniteDimensional (artinGaloisDef_1536 s) (artinGaloisDef_1560 𝔽.Θ) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨𝒟⟩ := hD s (artinGaloisDef_1560 𝔽.Θ)
  have hn := hG b
  rw [coreArithmeticDef_1694] at hn
  generalize e₁ : polynomialRingsDef_764 G b = b₁ at hn
  generalize e₂ : polynomialRingsDef_764 G b₁ = b₂ at hn
  generalize e₃ : polynomialRingsDef_764 G b₂ = b₃ at hn
  generalize e₄ : polynomialRingsDef_764 G b₃ + artinGaloisDef_618 b = b₄ at hn
  rw [polynomialRingsDef_764] at e₁ e₂ e₃ e₄ hn
  have house : ∀ n, G b ≤ n → PolynomialRingsNs56 X n 𝔽.Θ := fun n h => (hH s X (G b) n 𝔽.Θ 𝔽.Θ hX).1 𝔽.hΘ.1 h
  have values := hV X (G b) b₁ s d _ _ 𝔽 hX (by omega) (by omega) (by omega)
  obtain ⟨S, root, par, pos, P, witt_subspace_prop_of_mvpoly_poly_lem_138, diff_det_eq_of_matrix_lem_6, h_step_hyp_6826, h_step_hyp_31388⟩ := hT X b₂ s (LinearRecurrenceSymbolsNs d) 𝔽.Θ 𝒟
    (artinGaloisDef_596 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj) hX hs (by omega) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun a => artin_galois_prop_lem_1580 hH hX (values a).1 (by omega)
  let 𝒯 : ArtinGaloisNs1068 𝒟 (artinGaloisDef_596 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj) X (G b₂) S := ⟨root, par, pos, P, witt_subspace_prop_of_mvpoly_poly_lem_138, diff_det_eq_of_matrix_lem_6, h_step_hyp_6826, h_step_hyp_31388⟩
  have family := hA X (G b) (G b₂) b₃ s d _ _ 𝔽 𝒟 S 𝒯 hX (by omega) (by omega) (by omega) (by omega)
    fun i => ⟨fun e => h0 ((σ i).toRingHom.injective (e.trans (map_zero _).symm)),
      fun e => h1 ((σ i).toRingHom.injective (e.trans (map_one _).symm))⟩
  obtain ⟨R⟩ := hR X b₄ s (LinearRecurrenceStruct22 d s S) 𝔽.Θ 𝒯.mvpolyPolyAbsDef hX (by omega)
    ((card_le_lem_394 hdb finrank_le_lem_260 S).trans (by omega)) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun φ => artin_galois_prop_lem_1580 hH hX (family φ).2 (by omega)
  by_cases hδ : aeval S₀.combinatorics_graph_eq_of_finrank_lem R.δ = 0
  · exact .inl ⟨R.δ, R.ne.1, (hS _ X (G b₄) (G' b) R.δ R.δ hX).1 R.small.2.1 (by omega), hδ⟩
  obtain ⟨𝓜, small, conjecture_proved_entry, val_exists_of_deriv_coeff_lem⟩ := hM X (G b₂) (G b₄) (G' b) s d 𝔽.Θ 𝒟 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj S 𝒯 R hX (by omega)
    (by omega) fun φ => (family φ).1
  have hfac : (G b + d).factorial ≤ (G b + b).factorial := Nat.factorial_le (by omega)
  obtain ⟨L, _, _, _, σ', ϑ, Γ, point, func, mem, hconj, hprim⟩ := hP X (G b) (G b₄) (G' b) s d F x₀ σ S₀.combinatorics_graph_eq_of_finrank_lem 𝔽 S
    𝒯.mvpolyPolyAbsDef R 𝓜 hd (by omega) val_exists_of_deriv_coeff_lem conjecture_proved_entry hδ (fun _ => rfl) rfl
  obtain ⟨g, A, gen, minor, frames⟩ := hQ X (G b₂) s d (artinGaloisDef_1560 𝔽.Θ) 𝒟 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj S 𝒯 L Γ
    (𝓜.val Empty.elim S₀.combinatorics_graph_eq_of_finrank_lem ϑ) func (fun φ => ⟨(family φ).1, mem φ⟩) (artin_galois_eq_lem_5224 𝔽) hprim (mvpoly_poly_eq_lem_1982 𝔽)
  rw [show (fun i => 𝓜.val Empty.elim S₀.combinatorics_graph_eq_of_finrank_lem ϑ (artinGaloisDef_294 i)) = fun i => σ' i x₀ from funext hconj] at gen frames
  refine .inr ⟨L, inferInstance, inferInstance, inferInstance, σ', _, ϑ, g, A, S, 𝓜, small, point, gen, minor,
    fun H coeff_ne_zero_of_val_lem => ?_⟩
  obtain ⟨β, π, hfr, hph⟩ := frames H coeff_ne_zero_of_val_lem
  refine ⟨β, π, fun a => ?_, ?_⟩
  · rw [congrFun (congrFun val_exists_of_deriv_coeff_lem.index.1 β) a]
    exact hfr a
  · rw [congrFun val_exists_of_deriv_coeff_lem.index.2 β]
    exact hph

theorem artin_galois_eq_lem_9754 : IsCoreArithmeticEqPred1354 := fun G _ hH hS hF hD hT hR hV hA hM hP hQ =>
  ⟨coreArithmeticDef_1694 G, fun _ _ hG => artin_galois_prop_lem_2336 hH hS hF hD hT hR hV hA hM hP hQ hG⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
