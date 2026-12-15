module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois266
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart86
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs156
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisIdeal
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : CoreArithmeticNs226 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (val_fld_6550 : ArtinGaloisStableNs (h.A.pl p.1.P).T h.ω p.1.P p.1.prime_eventually_lem u f)

theorem artin_galois_prop_lem_2990 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) (h.primeDef_242 p.1.ι S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  haveI : p.1.prime_eventually_lem.IsPrime := RingHom.ker_isPrime p.1.ι
  obtain ⟨d⟩ := ArtinGaloisNs156.schemes_curves_nonempty_of_mvpoly_poly_lem h p.2 p.1.prime_eventually_lem (prime_mem_lem_20 p.1.ι)
  have e1 := ArtinGaloisNs2668.artin_galois_prop_of_ideal_matrix_lem_2 h p d.val_fld_6550 d.ε d.hε d.prop_fld_734 d.hε0 d.hu d.hu' d.hcard
    (1 : Matrix κ κ (𝓞 L)) S
  rw [Matrix.map_one _ (map_zero _) (map_one _), CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem,
    OrderIso.apply_symm_apply] at e1
  rw [e1]
  exact (h.artin_galois_prop_of_ideal_prime_lem_18 p d.val_fld_6550 d.ε d.hε d.prop_fld_734 d.hε0 d.hu d.hu' d.hcard S).2

theorem artin_galois_prop_of_ideal_matrix_lem_6 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) ((h.primeDef_242 p.1.ι S).map (t.map p.1.ι)) =
      val_fld_6550.T'.artinGaloisDef_56 (val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p val_fld_6550 S)).map t)) := by
  exact ArtinGaloisNs2668.artin_galois_prop_of_ideal_matrix_lem_2 h p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard t S

theorem artin_galois_prop_of_ideal_matrix_lem_8 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.res p.1.P).M.rel (h.primeDef_242 p.1.ι (S.map (toF t))) ((h.primeDef_242 p.1.ι S).map (t.map p.1.ι)) ≤
      val_fld_6550.T'.rel (h.artinGaloisDef_266 p val_fld_6550 (S.map (toF t))) (val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p val_fld_6550 S)).map t)) := by
  set Y := h.primeDef_242 p.1.ι (S.map (toF t)) with h_step_hyp_54166
  set Z := (h.primeDef_242 p.1.ι S).map (t.map p.1.ι) with h_step_hyp_32496
  set B' := h.artinGaloisDef_266 p val_fld_6550 (S.map (toF t)) with hB'
  set X := val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p val_fld_6550 S)).map t) with h_step_hyp_53260
  have h_le_hyp_10358 : Z ≤ Y := h.artin_galois_le_of_matrix_lem_10 p.1.ι p.2 t S
  have matrix_linear_le_lem_250 := (h.A.res p.1.P).M.rel_add (bot_le : (⊥ : (h.A.res p.1.P).M.toCoreArithmeticNs170.Sub κ') ≤ Z) h_le_hyp_10358
  have h_ne_hyp_224 : (h.A.res p.1.P).M.rel Y Z ≠ ⊤ := ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem Y Z
  have h_step_hyp_11460 : (h.A.res p.1.P).M.rel Z ⊥ ≠ ⊤ := ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem Z ⊥
  have h_lt_hyp_236 : ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) Y = ((h.A.res p.1.P).M.rel Y Z).toReal +
      ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) Z := by
    change ((h.A.res p.1.P).M.rel Y ⊥).toReal = _ + ((h.A.res p.1.P).M.rel Z ⊥).toReal
    rw [matrix_linear_le_lem_250, ENNReal.toReal_add h_ne_hyp_224 h_step_hyp_11460]
  have hY : ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) Y = val_fld_6550.T'.artinGaloisDef_56 B' := by
    rw [h_step_hyp_54166, h.artin_galois_prop_lem_2990 p (S.map (toF t))]
    exact (h.artin_galois_prop_of_ideal_prime_lem_18 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard (S.map (toF t))).2.symm
  have IsConvexMeasureExistsPred82 : ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res p.1.P).M) Z = val_fld_6550.T'.artinGaloisDef_56 X :=
    ArtinGaloisNs2668.artin_galois_prop_of_ideal_matrix_lem_2 h p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard t S
  have hXC : X ∈ val_fld_6550.T'.C κ' := val_fld_6550.prop_fld_2064 t _ (h.artin_galois_prop_of_ideal_prime_lem_18 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard S).1.1
  have hcf : val_fld_6550.T'.rel X (val_fld_6550.T'.tensorPower 1 (val_fld_6550.T'.o.pow κ')) ≠ ⊤ := CoreArithmeticNs3282.core_arithmetic_ne_lem_116 hXC 1
  have h_eq_hyp_6180 := CoreArithmeticNs3730.convex_measure_le_lem_2974 _ B' X (val_fld_6550.T'.tensorPower 1 (val_fld_6550.T'.o.pow κ'))
  by_cases hb : val_fld_6550.T'.rel B' X = ⊤
  · rw [hb]; exact le_top
  rw [← ENNReal.toReal_le_toReal h_ne_hyp_224 hb]
  have h1 : val_fld_6550.T'.artinGaloisDef_56 B' ≤ (val_fld_6550.T'.rel B' X).toReal + val_fld_6550.T'.artinGaloisDef_56 X := by
    unfold Closed2.artinGaloisDef_56
    rw [← ENNReal.toReal_add hb hcf]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, hcf⟩) h_eq_hyp_6180
  linarith

theorem artin_galois_prop_of_prime_lem_36 {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) {κ : Type} [Fintype κ] (i₁ i₂ : DecidableEq κ)
    (S : h.W.M.Sub κ) : (letI := i₁; h.primeDef_242 ι S) = (letI := i₂; h.primeDef_242 ι S) := by
  cases Subsingleton.elim i₁ i₂
  rfl

def polynomialRingsDef_1170 (ε : ℕ → 𝓞 L) (hε : IsIdealMemPred8 p.1.P ε) (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ p.1.prime_eventually_lem ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ p.1.prime_eventually_lem →
      ε N ∈ h_ideal_hyp_140 ^ N)
    (hu : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω ε u) (hu' : CoreArithmeticStruct310 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.prime_eventually_lem) = (p.1.P : ℕ) ^ f) : CoreArithmeticNs2216 (h.IsPrimeZmodLtPred4 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard) p.1.ι (h.A.res p.1.P).M where
  ker := rfl
  val_fld_6486 := (h.A.res p.1.P).mass
  red {κ} _ := by
    classical
    exact ⟨h.primeDef_242 p.1.ι, fun _ _ hS => h.artin_galois_le_lem_974 p.1.ι hS⟩
  convex_measure_eq_lem_6836 S := by
    classical
    exact h.artin_galois_prop_lem_2990 p S
  witt_subspace_eq_lem_2762 := (h.artin_galois_prop_of_prime_lem_36 p.1.ι _ _ ⊤).trans (h.matrix_eq_lem_302 p.1.ι)
  matrix_linear_eq_of_finrank_lem_2 S S' := by
    classical
    exact (h.artin_galois_prop_of_prime_lem_36 p.1.ι _ _ _).trans (h.artin_galois_eq_lem_3602 p.1.ι p.2 S S')
  convex_measure_le_of_matrix_lem_34 t S := by
    classical
    exact h.artin_galois_le_of_matrix_lem_10 p.1.ι p.2 t S
  prop_fld_1956 t S := by
    classical
    exact h.artin_galois_prop_of_ideal_matrix_lem_8 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard t S
  prop_fld_2214 t S := by
    classical
    exact h.artin_galois_prop_of_ideal_matrix_lem_6 p val_fld_6550 ε hε prop_fld_734 hε0 hu hu' hcard t S

end Ext

end AnalyticZeroFree.Field
